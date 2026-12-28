module

public import Arda.Types

@[expose] public section

namespace Arda

def hasNonWhitespace (s : String) : Bool :=
  s.toList.any fun c => !c.isWhitespace && 32 ≤ c.toNat && c.toNat != 127

def optionNonBlank : Option String → Bool
  | none => false
  | some s => hasNonWhitespace s

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isSha256Hex (s : String) : Bool :=
  s.toList.length == 64 && s.toList.all isLowerHexChar

def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c == '/' then
      [] :: splitSlash rest
    else
      match splitSlash rest with
      | [] => [[c]]
      | seg :: segs => (c :: seg) :: segs

def verdictOfErrors {ε : Type} : List ε → CheckVerdict ε
  | [] => .admitted
  | e :: es => .refused e es

def admissionOfErrors {ε α : Type} (value : α) : List ε → AdmissionResult ε α
  | [] => .admitted value
  | e :: es => .refused e es

namespace Seed

def collisionErrors : List SeedEntry → List SeedError
  | [] => []
  | e :: rest =>
    let hits := rest.filterMap fun other =>
      if e.seed == other.seed then
        if e.seedNamespace == other.seedNamespace then
          some (.duplicateSeed e.seed)
        else
          some (.crossNamespaceCollision e.seed)
      else
        none
    hits ++ collisionErrors rest

def validateSeeds (ledger : SeedLedger) : CheckVerdict SeedError :=
  let emptyErrs := if ledger.entries.isEmpty then [.emptySeedLedger] else []
  let originErrs := ledger.entries.filterMap fun e =>
    if hasNonWhitespace e.origin then none else some (.blankSeedOrigin e.seed)
  let dupErrs := collisionErrors ledger.entries
  let retiredReuseErrs := ledger.entries.filterMap fun e =>
    if ledger.retiredHoldoutSeeds.contains e.seed then
      some (.retiredHoldoutReuse e.seed)
    else
      none
  let retiredDropErrs := ledger.previousRetiredHoldoutSeeds.filterMap fun s =>
    if ledger.retiredHoldoutSeeds.contains s then
      none
    else
      some (.retiredHoldoutDropped s)
  verdictOfErrors (emptyErrs ++ originErrs ++ dupErrs ++ retiredReuseErrs ++ retiredDropErrs)

end Seed

end Arda
