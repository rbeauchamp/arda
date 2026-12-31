module

public import Arda.Help
public import Arda.Sha256
public import Arda.Store

@[expose] public section

namespace Arda.CLI

open Arda
open Arda.Help
open Arda.Json
open Arda.Sha256
open Arda.Store

def toolVersion : String := "0.2.1"

def readTextArg (path : String) : IO String := do
  if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path

def pathExistsLstat (p : System.FilePath) : IO Bool :=
  try let _ ← p.symlinkMetadata; pure true catch _ => pure false

def emitVerdict {ε : Type} (fmt : ε → String) : CheckVerdict ε → IO UInt32
  | .admitted => do IO.println "ADMITTED"; return 0
  | .refused e es => do IO.eprintln ("REFUSED " ++ " ".intercalate ((e :: es).map fmt)); return 1

def emitVerdictWith {ε : Type} (fmt : ε → String) (summary : String) : CheckVerdict ε → IO UInt32
  | .admitted => do IO.println s!"ADMITTED {summary}"; return 0
  | .refused e es => do IO.eprintln ("REFUSED " ++ " ".intercalate ((e :: es).map fmt)); return 1

def emitAdmission {ε α : Type} (fmtE : ε → String) (fmtA : α → String) : AdmissionResult ε α → IO UInt32
  | .admitted v => do IO.println s!"ADMITTED {fmtA v}"; return 0
  | .refused e es => do IO.eprintln ("REFUSED " ++ " ".intercalate ((e :: es).map fmtE)); return 1

def runSeedsImport (args : List String) : IO UInt32 := do
  let (kv, bf, pos) ← IO.ofExcept (parseFlagMap ["--retire-holdout"] ["--db", "--namespace", "--origin", "--campaign"] args)
  let db ← IO.ofExcept (reqFlag kv "--db")
  let retireHoldout := bf.contains "--retire-holdout"
  let ns ← match optFlag kv "--namespace" with
    | some s => IO.ofExcept (parseNamespaceStr s)
    | none => if retireHoldout then pure .blindHoldout else IO.ofExcept (reqFlag kv "--namespace" >>= parseNamespaceStr)
  if retireHoldout && ns != .blindHoldout then throw <| IO.userError "--retire-holdout requires --namespace blind_holdout"
  let origin ← IO.ofExcept (reqFlag kv "--origin")
  let campaign ← IO.ofExcept (reqFlag kv "--campaign")
  unless Arda.hasNonWhitespace campaign do throw <| IO.userError "blank --campaign"
  let [srcPath] := pos | throw <| IO.userError "seeds import requires exactly one input file or '-'"
  let seeds ← IO.ofExcept (parseSeedInput (← readTextArg srcPath))
  if seeds.isEmpty then throw <| IO.userError "no seeds found in input"
  let incoming := seeds.map fun s => { seed := s, seedNamespace := ns, origin : SeedEntry }
  let (verdict, summary) ← withWriteTx db fun conn => do
    let (active, retired) ← loadSeeds conn
    let vPre := Arda.Seed.validateSeeds { entries := active ++ incoming, retiredHoldoutSeeds := retired, previousRetiredHoldoutSeeds := retired }
    let (v, postActive, postRetired) :=
      match vPre with
      | .refused _ _ => (vPre, active, retired)
      | .admitted =>
        if retireHoldout then
          (Arda.Seed.validateSeeds { entries := active, retiredHoldoutSeeds := retired ++ seeds, previousRetiredHoldoutSeeds := retired }, active, retired ++ seeds)
        else (vPre, active ++ incoming, retired)
    match v with
    | .admitted =>
      for e in incoming do insertSeed conn e retireHoldout campaign
      return (true, (v, formatSeedSummary postActive postRetired))
    | .refused _ _ => return (false, (v, ""))
  emitVerdictWith formatSeedError summary verdict

def runSeedsAllocate (args : List String) : IO UInt32 := do
  let (kv, bf, pos) ← IO.ofExcept (parseFlagMap ["--retire-holdout"] ["--db", "--namespace", "--origin", "--campaign", "--count", "--start"] args)
  unless pos.isEmpty do throw <| IO.userError s!"unexpected positional arguments: {pos}"
  let db ← IO.ofExcept (reqFlag kv "--db")
  let ns ← IO.ofExcept (reqFlag kv "--namespace" >>= parseNamespaceStr)
  let origin ← IO.ofExcept (reqFlag kv "--origin")
  let campaign ← IO.ofExcept (reqFlag kv "--campaign")
  unless Arda.hasNonWhitespace campaign do throw <| IO.userError "blank --campaign"
  let count ← IO.ofExcept (reqFlag kv "--count" >>= parsePosNat "--count")
  let start ← match optFlag kv "--start" with | some s => IO.ofExcept (parseCanonicalUInt64 s) | none => pure 1
  let retireHoldout := bf.contains "--retire-holdout"
  if retireHoldout && ns != .blindHoldout then throw <| IO.userError "--retire-holdout requires --namespace blind_holdout"
  let (verdict, summary, allocated) ← withWriteTx db fun conn => do
    let (active, retired) ← loadSeeds conn
    let proposed ← IO.ofExcept (proposeDisjointSeeds (active.map (·.seed) ++ retired) start count)
    let entries := proposed.map fun s => { seed := s, seedNamespace := ns, origin : SeedEntry }
    let vPre := Arda.Seed.validateSeeds { entries := active ++ entries, retiredHoldoutSeeds := retired, previousRetiredHoldoutSeeds := retired }
    let (v, postActive, postRetired) :=
      match vPre with
      | .refused _ _ => (vPre, active, retired)
      | .admitted =>
        if retireHoldout then
          (Arda.Seed.validateSeeds { entries := active, retiredHoldoutSeeds := retired ++ proposed, previousRetiredHoldoutSeeds := retired }, active, retired ++ proposed)
        else (vPre, active ++ entries, retired)
    match v with
    | .admitted =>
      for e in entries do insertSeed conn e retireHoldout campaign
      return (true, (v, formatSeedSummary postActive postRetired, proposed))
    | .refused _ _ => return (false, (v, "", []))
  let code ← emitVerdictWith formatSeedError summary verdict
  if code == 0 then for s in allocated do IO.println (toString s)
  return code

def runSeedsRetire (args : List String) : IO UInt32 := do
  let (kv, _, pos) ← IO.ofExcept (parseFlagMap [] ["--db"] args)
  let db ← IO.ofExcept (reqFlag kv "--db")
  let [srcPath] := pos | throw <| IO.userError "seeds retire requires exactly one input file or '-'"
  unless ← (System.FilePath.mk db).pathExists do throw <| IO.userError s!"database does not exist: {db}"
  let seeds ← IO.ofExcept (parseSeedInput (← readTextArg srcPath))
  let res ← withWriteTx db fun conn => do
    let (active, retired) ← loadSeeds conn
    let r := Arda.Seed.retireHoldoutSeeds { active, retired, toRetire := seeds }
    match r with
    | .admitted _ =>
      for s in seeds do retireSeed conn s
      return (true, r)
    | .refused _ _ => return (false, r)
  emitAdmission formatSeedRetireError (fun post => formatSeedSummary post.entries post.retiredHoldoutSeeds) res

def runSeedsCheck (args : List String) : IO UInt32 := do
  let (kv, _, pos) ← IO.ofExcept (parseFlagMap [] ["--db"] args)
  unless pos.isEmpty do throw <| IO.userError s!"unexpected positional arguments: {pos}"
  let (active, retired) ← withReadDb (← IO.ofExcept (reqFlag kv "--db")) loadSeeds
  let v := Arda.Seed.validateSeeds { entries := active, retiredHoldoutSeeds := retired, previousRetiredHoldoutSeeds := retired }
  emitVerdictWith formatSeedError (formatSeedSummary active retired) v

def runSources (persist : Bool) (args : List String) : IO UInt32 := do
  let (kv, _, pos) ← IO.ofExcept (parseFlagMap [] ["--db", "--audit"] args)
  unless pos.isEmpty do throw <| IO.userError s!"unexpected positional arguments: {pos}"
  let db ← IO.ofExcept (reqFlag kv "--db")
  let audit? ← match optFlag kv "--audit" with
    | some p => some <$> IO.ofExcept (parse (← readTextArg p) >>= decodePriorArtAudit)
    | none => if persist then throw <| IO.userError "missing required flag '--audit'" else pure none
  let evalWith (existing : List PriorArtRecord) : CheckVerdict PriorArtError × List PriorArtRecord :=
    match audit? with
    | some audit =>
      let merged := mergePriorArtRecords existing audit.records
      (Arda.Source.validatePriorArt { audit with records := merged, previousRecords := existing ++ audit.previousRecords }, merged)
    | none =>
      (Arda.Source.validatePriorArt { searchScope := "db", records := existing, previousRecords := existing, citations := [], requiresZeroUnreadPredating := false }, existing)
  let (verdict, finalRecs) ← if persist then
    withWriteTx db fun conn => do
      let (v, merged) := evalWith (← loadSources conn)
      match v with
      | .admitted =>
        if let some audit := audit? then for r in audit.records do upsertSource conn r
        return (true, (v, merged))
      | .refused _ _ => return (false, (v, merged))
  else withReadDb db fun conn => return evalWith (← loadSources conn)
  emitVerdictWith formatPriorArtError (formatSourceSummary finalRecs) verdict

def runCheck (args : List String) : IO UInt32 := do
  match args with
  | ["--seeds", p] => emitVerdict formatSeedError (Arda.Seed.validateSeeds (← IO.ofExcept (parse (← readTextArg p) >>= decodeSeedLedger)))
  | ["--prior-art", p] => emitVerdict formatPriorArtError (Arda.Source.validatePriorArt (← IO.ofExcept (parse (← readTextArg p) >>= decodePriorArtAudit)))
  | ["--outcome", p] => emitAdmission formatOutcomeError formatOutcomeKind (Arda.Campaign.validateCampaignOutcome (← IO.ofExcept (parse (← readTextArg p) >>= decodeCampaignOutcome)))
  | ["--clean-room", p] => emitVerdict formatCleanRoomError (Arda.Hygiene.validateCleanRoom (← IO.ofExcept (parse (← readTextArg p) >>= decodeStagedManifest)))
  | _ => throw <| IO.userError "check expects one of --seeds, --prior-art, --outcome, or --clean-room <json|->"

def roFileRight : IO.FileRight := { user := { read := true }, group := { read := true }, other := { read := true } }
def roDirRight : IO.FileRight := { user := { read := true, execution := true }, group := { read := true, execution := true }, other := { read := true, execution := true } }
def rwDirRight : IO.FileRight := { user := { read := true, write := true, execution := true }, group := {}, other := {} }

partial def setTreeReadOnly (dir : System.FilePath) : IO Unit := do
  for entry in ← dir.readDir do
    if (← entry.path.symlinkMetadata).type == .dir then
      setTreeReadOnly entry.path
      IO.setAccessRights entry.path roDirRight
    else IO.setAccessRights entry.path roFileRight

partial def removeTreeForce (dir : System.FilePath) : IO Unit := do
  if ← pathExistsLstat dir then
    ignoring (IO.setAccessRights dir rwDirRight)
    for entry in ← dir.readDir do
      if (← entry.path.symlinkMetadata).type == .dir then removeTreeForce entry.path
      else
        ignoring (IO.setAccessRights entry.path rwDirRight)
        ignoring (IO.FS.removeFile entry.path)
    ignoring (IO.FS.removeDir dir)

def runRefereeStage (args : List String) : IO UInt32 := do
  let (kv, _, pos) ← IO.ofExcept (parseFlagMap [] ["--manifest", "--source-dir", "--out-dir", "--stage-kind"] args)
  unless pos.isEmpty do throw <| IO.userError s!"unexpected positional arguments: {pos}"
  let srcDir := System.FilePath.mk (stripTrailingSlashes (← IO.ofExcept (reqFlag kv "--source-dir")))
  let outDir := System.FilePath.mk (stripTrailingSlashes (← IO.ofExcept (reqFlag kv "--out-dir")))
  let flagKind? ← match optFlag kv "--stage-kind" with | some s => some <$> IO.ofExcept (parseStageKindStr s) | none => pure none
  if ← pathExistsLstat outDir then throw <| IO.userError s!"refusing existing --out-dir: {outDir}"
  if (← srcDir.symlinkMetadata).type != .dir then throw <| IO.userError s!"--source-dir is not a real directory: {srcDir}"
  let inp ← IO.ofExcept (parse (← readTextArg (← IO.ofExcept (reqFlag kv "--manifest"))) >>= decodeStageManifestInput)
  let stageKind ← match inp.stageKind?, flagKind? with
    | some a, some b => if a == b then pure a else throw <| IO.userError "--stage-kind disagrees with manifest"
    | some a, none => pure a | none, some b => pure b | none, none => pure .refereePacket
  let mut staged : List StagedArtifact := []
  let mut payloads : List (String × ByteArray × String) := []
  let mut seenPaths : List (String × String × Bool) := []
  for f in inp.expectedFrozenArtifacts do
    if (f.path.splitOn "/").head?.map String.toLower == some "manifest.sha256" then
      throw <| IO.userError s!"manifest must not collide with reserved MANIFEST.sha256: {f.path}"
    for (p, isDir) in (pathPrefixes f.path).map (·, true) ++ [(f.path, false)] do
      let low := p.toLower
      if let some (orig, _, origIsDir) := seenPaths.find? (·.2.1 == low) then
        if orig != p then
          throw <| IO.userError s!"case-colliding artifact paths refused: '{orig}' vs '{p}'"
        if origIsDir != isDir then
          throw <| IO.userError s!"file/directory path collision refused: '{p}'"
      else
        seenPaths := (p, low, isDir) :: seenPaths
    if Arda.Hygiene.isSafeRelativePath f.path then
      for pre in pathPrefixes f.path do
        if ← pathExistsLstat (srcDir / pre) then
          if (← (srcDir / pre).symlinkMetadata).type != .dir then throw <| IO.userError s!"refusing non-directory path component: {pre}"
      let full := srcDir / f.path
      if ← pathExistsLstat full then
        if (← full.symlinkMetadata).type != .file then throw <| IO.userError s!"refusing non-regular source artifact: {f.path}"
        let bytes ← IO.FS.readBinFile full
        let some text := String.fromUTF8? bytes | throw <| IO.userError s!"non-UTF8 artifact refused: {f.path}"
        let sha := sha256Hex bytes
        staged := staged ++ [{ path := f.path, kind := f.kind, contentSha256 := sha, content := text }]
        payloads := payloads ++ [(f.path, bytes, sha)]
  let verdict := Arda.Hygiene.validateCleanRoom { stageKind, expectedFrozenArtifacts := inp.expectedFrozenArtifacts, stagedArtifacts := staged, computeLedger := inp.computeLedger }
  match verdict with
  | .refused _ _ => emitVerdict formatCleanRoomError verdict
  | .admitted =>
    let parentDir := outDir.parent.getD (System.FilePath.mk ".")
    let tmpDir := parentDir / s!".{outDir.fileName.getD "stage"}.staging.{← IO.Process.getPID}"
    if ← pathExistsLstat tmpDir then throw <| IO.userError s!"staging temp path already exists: {tmpDir}"
    try
      IO.FS.createDirAll tmpDir
      let mut manifestLines : List String := []
      for (rel, bytes, sha) in payloads.toArray.qsort (·.1 < ·.1) |>.toList do
        let dst := tmpDir / rel
        if let some parent := dst.parent then IO.FS.createDirAll parent
        IO.FS.writeBinFile dst bytes
        manifestLines := manifestLines ++ [s!"{sha}  {rel}"]
      IO.FS.writeFile (tmpDir / "MANIFEST.sha256") ("\n".intercalate manifestLines ++ "\n")
      setTreeReadOnly tmpDir
      IO.setAccessRights tmpDir roDirRight
      IO.FS.rename tmpDir outDir
      IO.println s!"ADMITTED {outDir}"
      return 0
    catch err => removeTreeForce tmpDir; throw err

def runRefereeUnseal (args : List String) : IO UInt32 := do
  let (kv, _, pos) ← IO.ofExcept (parseFlagMap [] ["--verdicts-dir", "--min-referees"] args)
  unless pos.isEmpty do throw <| IO.userError s!"unexpected positional arguments: {pos}"
  let dir := System.FilePath.mk (stripTrailingSlashes (← IO.ofExcept (reqFlag kv "--verdicts-dir")))
  let minRefs ← IO.ofExcept (reqFlag kv "--min-referees" >>= parsePosNat "--min-referees")
  if (← dir.symlinkMetadata).type != .dir then throw <| IO.userError s!"--verdicts-dir is not a real directory: {dir}"
  let mut items : Array (String × String × String) := #[]
  for entry in ← dir.readDir do
    if !entry.fileName.startsWith "." then
      if (← entry.path.symlinkMetadata).type != .file then throw <| IO.userError s!"refusing non-regular verdict entry: {entry.fileName}"
      let bytes ← IO.FS.readBinFile entry.path
      let some text := String.fromUTF8? bytes | throw <| IO.userError s!"non-UTF8 verdict file: {entry.fileName}"
      unless Arda.hasNonWhitespace text do throw <| IO.userError s!"empty verdict file: {entry.fileName}"
      items := items.push (entry.fileName, sha256Hex bytes, text)
  if items.size < minRefs then IO.eprintln s!"REFUSED insufficient_sealed_verdicts:{minRefs}:{items.size}"; return 1
  for (name, sha, text) in items.qsort (·.1 < ·.1) do IO.println s!"=== VERDICT {name} sha256={sha} ==="; IO.println text
  return 0

def runExec (args : List String) : IO UInt32 := do
  match args with
  | "--" :: cmd :: cmdArgs => setPgid 0 0; (← IO.Process.spawn { cmd, args := cmdArgs.toArray }).wait
  | _ => throw <| IO.userError "exec requires: arda exec -- <cmd> [args...]"

def run (args : List String) : IO UInt32 := do
  try
    if let some h := helpFor args then IO.println h; return 0
    match args with
    | ["--version"] => IO.println s!"arda {toolVersion} (Lean {Lean.versionString})"; return 0
    | "seeds" :: "import" :: rest => runSeedsImport rest
    | "seeds" :: "allocate" :: rest => runSeedsAllocate rest
    | "seeds" :: "retire" :: rest => runSeedsRetire rest
    | "seeds" :: "check" :: rest => runSeedsCheck rest
    | "sources" :: "upsert" :: rest => runSources true rest
    | "sources" :: "check" :: rest => runSources false rest
    | "check" :: rest => runCheck rest
    | "referee" :: "stage" :: rest => runRefereeStage rest
    | "referee" :: "unseal" :: rest => runRefereeUnseal rest
    | "exec" :: rest => runExec rest
    | _ => IO.eprintln usageText; return 1
  catch err => IO.eprintln s!"arda: {err}"; return 1

end Arda.CLI
