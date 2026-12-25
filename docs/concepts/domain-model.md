# Conceptual Domain Model

`arda` separates its **Owner Contract** (what the research discipline guarantees, in [INTENT.md](../../INTENT.md)) from its **execution mechanics** (specific reasoning engines, agent harnesses, orchestration topologies, storage formats, isolation mechanisms, search algorithms, literature tools, verification toolchains, or operational tuning constants). This page formalizes the Owner Contract's domain concepts using Terry Halpin's **Object-Role Modeling (ORM 2)** for static state invariants and orthogonal **State Machines** for dynamic lifecycle transitions across time.

- **Sections 1–4 (ORM 2 Conceptual Schema):** Static truth — every irreducible public-API entity type, value type, atomic fact, and constraint that must hold in *any single snapshot* of the world (independent of storage schemas, wire formats, or execution topology), with Diagram B's mandatory (`● ↔`) outcome and handoff roles explicitly scoped as the **Campaign Completion Invariant** (`0` while `Campaign State ∈ {Active, PausedForOwner, TerminalHalt, Aborted}`, and `1` iff `Campaign State = HandoffReady`).
- **Section 5 (Orthogonal State Machines):** Dynamic truth — which *transitions* between valid ORM states are legal or forbidden over time without forcing any fixed sequential execution topology.

## ORM 2 Reading Key

Every constraint sits directly on **each entity's own side** of the predicate box (read `Subject --- [verb] --> Object` as *"Subject `<verb>` Object"*):

| Symbol | Placement | Meaning in Halpin ORM 2 (Population Table) |
| :--- | :--- | :--- |
| **`●`** | On an entity's connector | **Mandatory role:** every instance of this entity plays this role **at least once** (`>= 1`). *(Absent = optional, `0+`.)* |
| **`↔`** | On an entity's connector | **Single-role uniqueness:** each instance of this entity plays this role **at most once** (`<= 1`). *(Absent = repeatable / many.)* |
| **`● ↔`** | On an entity's connector | **Mandatory + Unique:** plays this role **exactly once** (`1`). |
| **`[↔ verb]`** | Inside the predicate box | **Spanning uniqueness (M:N):** neither entity alone is unique; the `(Subject, Object)` pair is unique. |
| **`A ==> B`** / **`⊗⊙`** | Thick arrow / hexagon | **`A ==> B`** = subtype specialization (`B` is a subtype of `A`); **`⊗⊙`** = mutually exclusive & exhaustive subtype partition. |
| **`U1`** | Hexagon linked to predicates | **External uniqueness constraint:** the combined tuple across linked roles is unique per entity. |
| Solid vs. Dashed oval | Node shape | **Solid stadium** = Entity Type; **Dashed stadium** = Value Type; **Rectangle** = Predicate / Fact Type. |

---

## 1. ORM 2 Diagram A — Ownership, Campaigns, Prior Art, Hypotheses & Isolated Evaluation

```mermaid
flowchart TD
    classDef val stroke-dasharray: 5 5;

    Actor(["Actor"])
    HOwner(["Human Owner"])
    Target(["Target Project (External, Not arda)"])
    Campaign(["Research Campaign"])
    CState(["Campaign State (Active | PausedForOwner | HandoffReady | TerminalHalt | Aborted)"])
    Remit(["Campaign Remit (Non-Vacuous)"])

    class CState val;

    Actor ==> HOwner

    F_Directs["↔ directs"]
    F_Auth["authorized by"]
    F_GovAct["↔ pause-resolved or aborted by"]
    F_Targets["targets"]
    F_CState["in state"]
    F_Gov["governed by"]

    HOwner ---|"●"| F_Directs
    F_Directs -->|"●"| Target
    Campaign ---|"● ↔"| F_Auth
    F_Auth --> Actor
    Campaign --- F_GovAct
    F_GovAct --> Actor
    Campaign ---|"● ↔"| F_Targets
    F_Targets --> Target
    Campaign ---|"● ↔"| F_CState
    F_CState --> CState
    Campaign ---|"● ↔"| F_Gov
    F_Gov -->|"● ↔"| Remit

    Sphere(["Evaluation Sphere"])
    F_SphOf["belongs to"]
    Sphere ---|"● ↔"| F_SphOf
    F_SphOf --> Target

    Part_Sph{{"⊗⊙ Disjoint Exhaustive Partition"}}
    Sphere ==> Part_Sph
    ExpSph(["Exploratory Sphere"])
    HoldSph(["Blind Holdout Sphere"])
    SealSph(["Sealed Target Sphere"])
    Part_Sph ==> ExpSph
    Part_Sph ==> HoldSph
    Part_Sph ==> SealSph

    HState(["Holdout State (Untouched | Spent)"])
    class HState val;
    F_HState["in state"]
    F_Excl["↔ excludes"]
    HoldSph ---|"● ↔"| F_HState
    F_HState --> HState
    Remit --- F_Excl
    F_Excl --> SealSph

    Source(["Prior-Art Source (Revision-Pinned)"])
    F_Surveys["↔ surveys"]
    Campaign --- F_Surveys
    F_Surveys --> Source

    Part_PA{{"⊗⊙ Disjoint Exhaustive Partition"}}
    Source ==> Part_PA
    PA_Unread(["Unread"])
    PA_Abs(["Abstract-Only"])
    PA_Read(["Read-Verified"])
    Part_PA ==> PA_Unread
    Part_PA ==> PA_Abs
    Part_PA ==> PA_Read

    Prov(["Primary Provenance (Revision-Pinned Full-Source Record)"])
    class Prov val;
    F_Prov["verified by"]
    PA_Read ---|"● ↔"| F_Prov
    F_Prov --> Prov

    Hyp(["Hypothesis"])
    FrozenHyp(["Frozen Hypothesis"])
    Rival(["Rival Steelman"])
    NovClass(["Novelty Classification (Structural Novelty | Parameter Retuning | Prior-Art Adaptation)"])
    Epi(["Epistemic Status (Conjectured | Constructed | Assumed | Observed | Formally Argued | Machine-Checked | Falsified | Unresolved)"])

    class NovClass,Epi val;

    Hyp ==> FrozenHyp

    F_Inv["investigates"]
    F_AuthBy["authored by"]
    F_Nov["classified as"]
    F_HypEpi["↔ carries status"]
    F_Pred["↔ predates in scope"]
    F_RivalOf["defined for"]
    F_Comp["↔ compared against"]

    Campaign --- F_Inv
    F_Inv -->|"● ↔"| Hyp
    Hyp ---|"● ↔"| F_AuthBy
    F_AuthBy --> Actor
    Hyp ---|"● ↔"| F_Nov
    F_Nov --> NovClass
    Hyp ---|"●"| F_HypEpi
    F_HypEpi --> Epi
    Source --- F_Pred
    F_Pred --> Hyp
    Rival ---|"● ↔"| F_RivalOf
    F_RivalOf --> Target
    Hyp --- F_Comp
    F_Comp --> Rival

    ExpRun(["Exploratory Run"])
    HoldCheck(["One-Shot Blind Holdout Check"])
    StatCtrl(["Statistical Error Control (Non-Empty)"])
    HoldRes(["Holdout Result (Passed | Failed)"])

    class StatCtrl,HoldRes val;

    F_ExpBy["executed by"]
    F_ExpTests["tests"]
    F_ExpRival["↔ compares"]
    F_ExpOn["runs on"]
    F_ExpStat["governed by"]
    F_HoldTests["tests"]
    F_HoldOn["runs on"]
    F_HoldStat["governed by"]
    F_HoldRes["yields"]

    ExpRun ---|"● ↔"| F_ExpBy
    F_ExpBy --> Actor
    ExpRun ---|"● ↔"| F_ExpTests
    F_ExpTests --> Hyp
    ExpRun --- F_ExpRival
    F_ExpRival --> Rival
    ExpRun ---|"● ↔"| F_ExpOn
    F_ExpOn --> ExpSph
    ExpRun ---|"↔; ● if empirical/multi-hyp"| F_ExpStat
    F_ExpStat --> StatCtrl

    HoldCheck ---|"● ↔"| F_HoldTests
    F_HoldTests -->|"↔"| FrozenHyp
    HoldCheck ---|"● ↔"| F_HoldOn
    F_HoldOn -->|"↔"| HoldSph
    HoldCheck ---|"● ↔"| F_HoldStat
    F_HoldStat --> StatCtrl
    HoldCheck ---|"● ↔"| F_HoldRes
    F_HoldRes --> HoldRes
```

---

## 2. ORM 2 Diagram B — Review History, Campaign Completion Invariant, Three-Way Honest Outcomes & Handoff Boundary

While `Campaign State ∈ {Active, PausedForOwner}`, a **Research Campaign** may submit `0..*` **Referee Packets** (across initial review and bounded repair rounds, each explicitly linking to the **Hypothesis**(es) it evaluates) while holding `0` **Campaign Outcomes** and `0` **Handoff Packages**. A campaign in **Terminal Halt** (`TerminalHalt`) or `Aborted` preserves its full submitted **Referee Packet** and **Blind Review** history with `0` **Campaign Outcomes** and `0` **Handoff Packages**. Under the **Campaign Completion Invariant** (`Campaign State = HandoffReady`), the campaign concludes with **exactly one** (`1 iff HandoffReady`) mutually exclusive **Campaign Outcome** evidenced by its final accepted **Referee Packet**, inheriting its honest per-claim **Epistemic Status** directly from its linked **Hypothesis**(es) (single authoritative mechanism), and delivers **exactly one** (`● ↔`) reproducible **Handoff Package** stopping strictly before **Target Project** adoption and integration.

```mermaid
flowchart TD
    classDef val stroke-dasharray: 5 5;

    Campaign(["Research Campaign"])
    Packet(["Referee Packet (Complete Unedited Ledger)"])
    PrimEv(["Primary Evidence"])
    Review(["Blind Review"])
    Actor(["Actor"])
    Verdict(["Review Verdict (Accepted | Repairable Defect | Disqualifying Rejection)"])

    class Verdict val;

    F_Submits["submits"]
    F_EvCamp["produced in"]
    F_Cont["↔ contains"]
    F_PktHyp["↔ evaluates"]
    F_Assesses["assesses"]
    F_CondBy["conducted by"]
    F_EmitsV["emits"]

    Campaign --- F_Submits
    F_Submits -->|"● ↔"| Packet
    PrimEv ---|"● ↔"| F_EvCamp
    F_EvCamp --> Campaign
    Packet ---|"●"| F_Cont
    F_Cont --> PrimEv
    Packet ---|"●"| F_PktHyp
    F_PktHyp --> Hyp
    Review ---|"● ↔"| F_Assesses
    F_Assesses --> Packet
    Review ---|"● ↔"| F_CondBy
    F_CondBy --> Actor
    Review ---|"● ↔"| F_EmitsV
    F_EmitsV --> Verdict

    U1{{"U1: unique (Referee Packet, Actor)"}}
    U1 -.- F_Assesses
    U1 -.- F_CondBy

    Outcome(["Campaign Outcome (at HandoffReady)"])
    Handoff(["Handoff Package"])
    ReproSpec(["Reproduction Specification (Non-Empty)"])

    class ReproSpec val;

    F_Concl["concludes with"]
    F_EvBy["evidenced by"]
    F_HPkg["packages"]
    F_Repro["specifies"]

    Campaign ---|"0..1; 1 iff HandoffReady"| F_Concl
    F_Concl -->|"● ↔"| Outcome
    Outcome ---|"● ↔"| F_EvBy
    F_EvBy -->|"↔"| Packet
    Handoff ---|"● ↔"| F_HPkg
    F_HPkg -->|"● ↔"| Outcome
    Handoff ---|"● ↔"| F_Repro
    F_Repro --> ReproSpec

    Part_Out{{"⊗⊙ Disjoint Exhaustive Partition"}}
    Outcome ==> Part_Out

    Out_Disc(["Verified Discovery Candidate"])
    Out_Neg(["Proved Obstruction or Negative Lesson"])
    Out_Base(["Verified Prior-Art Baseline"])

    Part_Out ==> Out_Disc
    Part_Out ==> Out_Neg
    Part_Out ==> Out_Base

    FrozenHyp(["Frozen Hypothesis"])
    HoldCheck(["One-Shot Blind Holdout Check"])
    Hyp(["Hypothesis"])
    Diag(["Causal Diagnosis (Non-Empty, Verbatim)"])
    PA_Read(["Read-Verified"])

    class Diag val;

    F_DiscCand["certifies"]
    F_DiscHold["confirmed by"]
    F_NegHyp["↔ diagnoses"]
    F_NegDiag["documented with"]
    F_HypDiag["diagnosed by"]
    F_BaseHyp["verifies"]
    F_BaseSrc["↔ grounded in"]

    Out_Disc ---|"● ↔"| F_DiscCand
    F_DiscCand -->|"↔"| FrozenHyp
    Out_Disc ---|"↔; ● if empirical/heuristic"| F_DiscHold
    F_DiscHold -->|"↔"| HoldCheck
    Out_Neg ---|"●"| F_NegHyp
    F_NegHyp --> Hyp
    Out_Neg ---|"● ↔"| F_NegDiag
    F_NegDiag --> Diag
    Hyp ---|"↔; ● if Falsified/Unresolved at HandoffReady"| F_HypDiag
    F_HypDiag --> Diag
    Out_Base ---|"● ↔"| F_BaseHyp
    F_BaseHyp -->|"↔"| Hyp
    Out_Base ---|"●"| F_BaseSrc
    F_BaseSrc --> PA_Read
```

---

## 3. ORM Verbalization (Elementary Fact Types & Static Constraints)

1. **Ownership, External Non-Self-Improvement Identity, Role Separation & Bounded Remits:**
   - **Actors and Human Owner Authority:** Every **Human Owner** is a subtype of **Actor**. Each **Target Project** is directed by **at least one** **Human Owner**, and each **Human Owner** directs **at least one** **Target Project** (`Human Owner ● [↔ directs] ● Target Project`). Only a **Human Owner** directing `Campaign.TargetProject` may resolve **genuine intent ambiguity**, cross or resolve the **Permanent Two-Rule Human Floor** (defined in [INTENT.md](../../INTENT.md): irreversible real-world/external/destructive/publication/spending/exposure/contamination doors, or weakening any verification, formal-proof, statistical, security, or kept owner guarantee), modify sealed-sphere exclusions, or expand human-declared scope/resource bounds. A **Human Owner** may optionally authorize a subordinate **Delegated Coordinator** (`Actor`, strictly distinct from `Human Owner`) to authorize campaigns or resolve non-floor, non-ambiguity pauses solely inside an existing Human Owner grant for that **Target Project**. **Unattended Automation** is strictly excluded from both `Campaign authorized by Actor` and `Campaign pause-resolved or aborted by Actor`.
   - **External Non-Self-Improvement Exclusion:** Every **Target Project** is strictly external to `arda` (`TargetProject ≠ arda`).
   - **Per-Campaign Role-Separation Join Exclusions:** For any **Research Campaign** `C`, define three actor sets over `(C, Actor)`:
     - `AuthOrResolver(C) = {A | C authorized by A ∨ C pause-resolved or aborted by A}` (every `A ∈ AuthOrResolver(C)` must hold valid Human Owner or bounded Delegated Coordinator authority on `C.TargetProject`, closing abort-washing as well as multi-Owner self-approval),
     - `Investigator(C) = {A | ∃H (C investigates H ∧ H authored by A) ∨ ∃R, H (C investigates H ∧ R tests H ∧ R executed by A)}`,
     - `BlindReferee(C) = {A | ∃P, V (C submits P ∧ V assesses P ∧ V conducted by A)}`.
     - **Per-Campaign Exclusions:** For every campaign `C`, `AuthOrResolver(C) ∩ (Investigator(C) ∪ BlindReferee(C)) = ∅` and `BlindReferee(C) ∩ Investigator(C) = ∅`.
   - **Research Campaign & Campaign Remit:** Each **Research Campaign** is authorized by **exactly one** **Actor**, targets **exactly one** **Target Project**, occupies **exactly one** **Campaign State** in `{Active, PausedForOwner, HandoffReady, TerminalHalt, Aborted}`, and is governed by **exactly one** non-vacuous **Campaign Remit** (`1:1`). Every **Campaign Remit** encapsulates a mandatory non-empty **Research Question**, a read-only **Target Boundary** (enforcing **Target-Boundary Non-Weakening**: the strictest intersection of `arda`'s invariants and all stricter target-declared rules), a frozen independently owned **Evaluation Protocol** (outside `Investigator(C)` control, immutable after admission, with ex-ante pre-registration of hypotheses, estimands, comparators, stopping rules, and error-control rules), an explicit non-vacuous **Resource Cap** (compute, spend, effort, or time bounds, including any opt-in scheduled or unattended execution grant), and optional custom **Ex-Ante Stop Triggers**. Missing or vacuous remits and self-initiated campaigns are refused at entry.
   - **Evaluation Spheres & Sealed-Sphere Exclusion:** Every **Evaluation Sphere** belongs to **exactly one** **Target Project** and falls into **exactly one** subtype of the disjoint exhaustive partition `Exploratory Sphere ⊗⊙ Blind Holdout Sphere ⊗⊙ Sealed Target Sphere` (guaranteeing pairwise sphere disjointness by ORM 2 subtype semantics). **Join Equality (`=`):** `{(Remit, Seal) | Remit excludes Seal} = {(Remit, Seal) | ∃C, T (C governed by Remit ∧ C targets T ∧ Seal belongs to T)}`. Isolation follows **Default-Deny / Explicit-Allowlist Isolation** closing both direct access and indirect side channels (such as shared state, telemetry, or external communication channels): no campaign activity may mutate the **Target Project** directly or indirectly or read, probe, or query any **Sealed Target Sphere** (behavioral non-mutation and air-gap invariants).
2. **Prior-Art Sources, Revision-Pinned Monotonic Provenance & Objective Novelty Blocking:**
   - Each **Research Campaign** surveys `0..*` revision-pinned **Prior-Art Sources** (`Campaign [↔ surveys] Prior-Art Source`). Materially revised editions of a work are distinct **Prior-Art Source** entities.
   - Every **Prior-Art Source** falls into **exactly one** subtype of `Unread ⊗⊙ Abstract-Only ⊗⊙ Read-Verified`. Only **Read-Verified** sources carry a mandatory-unique (`● ↔`) verifiable, revision-pinned **Primary Provenance** record establishing direct inspection of the full primary source.
   - `Prior-Art Source [↔ predates in scope] Hypothesis` satisfies **Join Subset (`⊆`)**: `{(C, S) | ∃H (C investigates H ∧ S predates in scope H)} ⊆ {(C, S) | C surveys S}`.
   - **Objective Zero-Unread Discovery Blocking Invariant:** Zero-Unread quantifies objectively over **every plausible predating primary source relevant to the claim's problem domain** (requiring an auditable search scope and empowering independent **Blind Referees** to conduct completeness checks and surface omitted predating sources). While any plausible predating source remains **Unread** or **Abstract-Only**, overlapping discovery claims remain **Unresolved** and cannot enter **Verified Discovery Candidate**. Honestly missed prior art enters SM2 as **Unread** (permitting full primary reading or honest reclassification to **Verified Prior-Art Baseline**); deliberate concealment or misrepresentation triggers **Disqualifying Rejection**.
3. **Hypotheses, Rival Steelmen, Exploratory Runs & One-Shot Cross-Campaign Holdouts:**
   - Each **Hypothesis** is investigated in **exactly one** **Research Campaign**, directly addresses `Campaign.Remit`'s **Research Question**, is authored by **exactly one** **Actor** (`Investigator(C)`), carries **exactly one** **Novelty Classification** in `{Structural Novelty, Parameter Retuning, Prior-Art Adaptation}` (an obstruction inquiry classifies the conjectured mechanism whose impossibility it tests), and carries **at least one** honest **Epistemic Status** per distinct scientific claim/sub-claim from `{Conjectured, Constructed, Assumed, Observed, Formally Argued, Machine-Checked, Falsified, Unresolved}`. **Structural Novelty** strictly excludes parameter retuning of an existing mechanism, algebraic reparameterization, variable renaming, trivial discretization, and inert extensions lacking subtractive necessity.
   - Each **Rival Steelman** is defined for **exactly one** **Target Project** (`Rival ● ↔ defined for -> Target`). `Hypothesis [↔ compared against] Rival Steelman` satisfies **Join Equality (`=`):** `Hyp.Campaign.Target = Rival.Target`. A fair **Rival Steelman** requires matched evaluation and tuning budget parity against the strongest relevant published baseline plus subtractive ablations of the claimed novel mechanism.
   - **Frozen Hypothesis** is a subtype of **Hypothesis** (locking design, parameters, and protocol at most once per `Hypothesis` via monotonic SM1c `Open -> Frozen`).
   - Each **Exploratory Run** is executed by **exactly one** **Actor** (`Investigator(C)`), tests **exactly one** **Hypothesis**, compares `0..*` same-target **Rival Steelmen** (`Join Subset`: every rival compared by a run testing `H` belongs to `H compared against Rival`; `Join Equality`: `ExpRun.Hyp.Campaign.Target = Rival.Target`), runs on **exactly one** **Exploratory Sphere** (`Join Equality`: `ExpRun.ExpSph.Target = ExpRun.Hyp.Campaign.Target`), and carries **Statistical Error Control** conditionally mandatory (`●`) for every empirical or multi-hypothesis run (optional for deterministic formal proof derivations). Unexecuted rankings never qualify as runs or primary evidence.
   - Each **Blind Holdout Sphere** carries **exactly one** **Holdout State** in `{Untouched, Spent}` (an `Untouched` sphere is an **Untouched Blind Holdout**). Distinct **Blind Holdout Spheres** belonging to a **Target Project** are **disjoint in underlying evaluation instances** (`∀ s1 ≠ s2 on Target: UnderlyingInstances(s1) ∩ UnderlyingInstances(s2) = ∅`).
   - Each **One-Shot Blind Holdout Check** tests **exactly one** **Frozen Hypothesis** (`1:0..1` — `↔` on `Frozen Hypothesis`), runs on **exactly one** **Blind Holdout Sphere** (`1:0..1` — `↔` on `Blind Holdout Sphere`, `Join Equality`: `HoldCheck.HoldSph.Target = HoldCheck.FrozenHyp.Campaign.Target`), is governed by **exactly one** declared **Statistical Error Control** (incorporating Target-scoped confirmatory multiplicity accounting across campaigns), and yields **exactly one** **Holdout Result** in `{Passed, Failed}`. **Static Exhaustion Implication:** `∀hc, s: (hc runs on s) → (s.HoldoutState = Spent)`. Executing a check permanently transitions that `Blind Holdout Sphere` (and retires its underlying evaluation instances across **all** current and future campaigns) to `Spent`, with zero bits of feedback ever entering exploratory search for this or any sibling hypothesis.
4. **Review History, Campaign Completion Invariant, Three-Way Outcomes & Handoff Boundary:**
   - **Complete Unedited Ledger & Independent Blind Review:** Each **Research Campaign** submits `0..*` **Referee Packets** (`Packet ● ↔ submitted by -> Campaign`). Each **Primary Evidence** artifact is produced in **exactly one** **Research Campaign** (`PrimEv ● ↔ produced in -> Campaign`), `Packet ● [↔ contains] Primary Evidence` satisfies **Join Subset (`⊆`)**: `{(C, E) | ∃P (C submits P ∧ P contains E)} ⊆ {(C, E) | E produced in C}`, and `Packet ● [↔ evaluates] Hypothesis` satisfies **Join Subset (`⊆`)**: `{(C, H) | ∃P (C submits P ∧ P evaluates H)} ⊆ {(C, H) | C investigates H}`. Every **Referee Packet** carries the **complete, unedited campaign evidence ledger** (zero cherry-picking of runs or trials) and strictly excludes unexecuted rankings, self-assessed confidence estimates, or persuasive author framing both alongside and embedded inside primary artifacts (**Anti-Anchoring Invariant**).
   - Each **Blind Review** assesses **exactly one** **Referee Packet**, is conducted by **exactly one** independently assigned **Actor** (`BlindReferee(C)`, never chosen, filtered, or replaced by `Investigator(C)` — unassigned reviews discharge nothing), and emits **exactly one** **Review Verdict** in `{Accepted, Repairable Defect, Disqualifying Rejection}` as a grounded claim-to-evidence audit in a fresh uncontaminated context. **External Uniqueness `U1`:** `(Referee Packet, Actor)` is unique across **Blind Review**. All assigned verdicts are sealed peer-blind, unsealed simultaneously for multi-referee panels, and preserved unedited; open **Repairable Defects** remain bound across repair rounds until explicitly resolved. Across a bounded repair round submitting a fresh `Referee Packet`, previously assigned `Blind Referees` may re-assess the fresh packet to verify closure of bound defects (distinct `(Referee Packet, Actor)` pairs satisfy `U1`), and any newly assigned referee operates in a fresh uncontaminated context without `Investigator(C)` selection or swapping.
   - **Campaign Completion Invariant (`Campaign State = HandoffReady`):**
     - `Campaign` concludes with **exactly one** **Campaign Outcome** (`0..1`; `1 iff HandoffReady`), evidenced by **exactly one** final **Referee Packet** (`Outcome ● ↔ evidenced by -> ↔ Packet`, `Join Equality`: `Outcome.Packet.Campaign = Outcome.Campaign`), and packaged by **exactly one** **Handoff Package** (`1:1`) specifying **exactly one** non-empty **Reproduction Specification**.
     - Across the campaign's **entire** submitted packet history, there are **zero** `Disqualifying Rejection` verdicts (`¬∃P, V (Campaign submits P ∧ V assesses P ∧ V emits Disqualifying Rejection)`).
     - On `Outcome.Packet`, **every** assigned **Blind Review** carries `Review Verdict = Accepted` (`0` unsettled `Repairable Defects`), with **at least two** (`>= 2`) `Accepted` reviews (hence `>= 2` distinct `Blind Referees` by `U1`) for **Verified Discovery Candidate**, and **at least one** (`>= 1`) `Accepted` review for **Proved Obstruction or Negative Lesson** or **Verified Prior-Art Baseline**.
     - Every **Campaign Outcome** belongs to **exactly one** subtype in `Verified Discovery Candidate ⊗⊙ Proved Obstruction or Negative Lesson ⊗⊙ Verified Prior-Art Baseline`, directly answers `Campaign.Remit`'s **Research Question**, derives its honest **Epistemic Status** set directly from its linked **Hypothesis**(es) (`F_HypEpi` — single authoritative mechanism preventing status inflation between Hypothesis and Outcome while admitting `Constructed` and disclosed non-vacuous `Assumed` auxiliary claims), and requires its final `Outcome.Packet` to evaluate every linked Hypothesis (`Join Subset` of `Packet evaluates Hyp`):
       1. **Verified Discovery Candidate:** Certifies **exactly one** `Frozen Hypothesis` (`Join Equality`: `Out_Disc.Campaign = Out_Disc.FrozenHyp.Campaign`, `Novelty Classification = Structural Novelty`, `0` plausible predating `Unread`/`Abstract-Only` sources). Let `S = EpistemicStatus(Out_Disc.FrozenHyp)`: strictly `S ∩ {Conjectured, Falsified, Unresolved} = ∅` AND `S ∩ {Observed, Formally Argued, Machine-Checked} ≠ ∅`. Whenever the claim is empirical, stochastic, empirically comparative, or heuristic-algorithmic, it unconditionally requires `>= 1` `Exploratory Run` beating `>= 1` same-target fair `Rival Steelman` (with subtractive ablations) AND **exactly one** `One-Shot Blind Holdout Check` (`Join Equality`: `HoldCheck.FrozenHyp = Out_Disc.FrozenHyp`, `Holdout Result = Passed`). Whenever the claim is a purely deductive, universally quantified formal discovery (including formally proved comparative separation theorems), it requires `Machine-Checked ∈ S` via an independent universal proof over an externally pinned non-vacuous target specification (zero exploratory threshold fitting; empirical runs never substitute for formal proof).
       2. **Proved Obstruction or Negative Lesson:** Diagnoses `>= 1` investigated `Hypothesis` (`Join Equality`: `Hyp.Campaign = Out_Neg.Campaign`), carries **exactly one** non-empty verbatim `Causal Diagnosis` (with honest `Epistemic Status` on every causal claim), satisfies non-triviality/non-fabricated-obstruction (serious candidate or non-trivial admissible regime), and satisfies `S ∩ {Conjectured, Unresolved} = ∅` AND `S ∩ {Formally Argued, Machine-Checked, Falsified} ≠ ∅` for `S = ⋃_{H ∈ Out_Neg.Hyps} EpistemicStatus(H)`. Furthermore, in **every** completing campaign (including multi-hypothesis discovery or baseline campaigns), **every** `Hypothesis` carrying `Falsified` or `Unresolved` status carries a mandatory verbatim `Causal Diagnosis` (`F_HypDiag`) bundled in the `Handoff Package`.
       3. **Verified Prior-Art Baseline:** Verifies **exactly one** remit-aligned **Hypothesis** (`Out_Base ● ↔ verifies -> ↔ Hyp`, `Join Equality`: `Out_Base.Hyp.Campaign = Out_Base.Campaign`, `Novelty Classification = Prior-Art Adaptation`), is grounded in `>= 1` `Read-Verified` `Prior-Art Source` (`Join Subset` of `Campaign surveys Source`), demonstrates faithful conformance to the cited primary specification with any domain adaptations explicitly disclosed, satisfies `S ∩ {Conjectured, Falsified, Unresolved} = ∅` AND `S ∩ {Observed, Formally Argued, Machine-Checked} ≠ ∅` for `S = EpistemicStatus(Out_Base.Hyp)`, and claims zero unpublished discovery credit (enforced structurally by `⊗⊙` disjointness from `Verified Discovery Candidate`).
   - **Pre-Adoption Handoff Boundary & Confidential Holdout Non-Disclosure:** Every **Handoff Package** delivers to the **Human Owner** / **Target Project** adoption boundary (derived via `Handoff -> Outcome -> Campaign -> Target Project`), stops strictly before Target Project adoption, target-owned formal gates, and integration (behavioral non-adoption boundary), and excludes confidential blind-holdout raw payloads from public lab-notebook publications.

---

## 4. Conceptual Schema Design Procedure (CSDP) Sample Fact Populations

### Table A — Legal Populations (Admitted at `HandoffReady`)

| Campaign & Target | Actors (`Auth` \| `Inv` \| `Referees`) | Remit & Prior-Art Scope | Hypothesis, Rival, Runs & Confirmatory Verification | Referee Packet(s) & Verdicts | Outcome, Epistemic Status & Handoff Package | Why Legal |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `camp-acorn-01` (`rbeauchamp/acorn`) | `Auth: h-owner-1`; `Inv: inv-1`; `Ref: ref-1, ref-2` (all disjoint) | `remit-a1` (frozen protocol, cap, `sealed-acorn` excluded); predating `src-a1, src-a2` `Read-Verified` (rev-pinned) | `hyp-a1` (`Frozen`, `Structural Novelty`, `{Constructed, Machine-Checked}`); deterministic formal proof derivations + deterministic formal separation theorem dominating `rival-a1` & ablation (`StatCtrl` unneeded); confirmed by independent `Machine-Checked` universal proof over externally pinned non-vacuous spec (`0` threshold fitting) | `pkt-a1` (evaluates `hyp-a1`; complete ledger) -> `ref-1, ref-2` peer-blind `Accepted` (`U1` holds) | **Verified Discovery Candidate** (derives `{Constructed, Machine-Checked}` from `hyp-a1`); `pkg-a1` + `repro-a1` delivered to `h-owner-1` (stops before target adoption) | Pure formal discovery on `rbeauchamp/acorn`: zero unread predating art, universal `Machine-Checked` proof + formal comparative separation (no fake holdout or `StatCtrl` forced), `Constructed` admitted alongside `Machine-Checked`, `>= 2` distinct blind referees, clean handoff. |
| `camp-emp-02` (`ext-fluid-sim`) | `Auth: h-owner-2`; `Inv: inv-2`; `Ref: ref-3, ref-4` (all disjoint) | `remit-b1` (frozen protocol, cap, `sealed-fluid` excluded); predating `src-b1, src-b2` `Read-Verified` | `hyp-b1` (`Open -> ArchivedNonWinning`, `Structural Novelty`, `{Falsified}`, verbatim `diag-b1` bundled) + `hyp-b2` (`Frozen`, `Structural Novelty`, `{Constructed, Observed}`); exploratory runs beat `rival-b1` & ablation under matched budget & `stat-b1`; `hold-chk-b1` on `hold-b1` (`Untouched -> Spent`, `Passed`, `stat-b1`) | `pkt-b1` (evaluates `hyp-b1, hyp-b2`; complete ledger incl. `hyp-b1` failures) -> `ref-3, ref-4` peer-blind `Accepted` | **Verified Discovery Candidate** (derives `{Constructed, Observed}` from `hyp-b2`); `pkg-b1` + `repro-b1` bundles discovery + verbatim `diag-b1` | Empirical multi-hypothesis discovery: passed one-shot holdout, matched-budget rival + ablation, `>= 2` distinct referees, clean SM1c `ArchivedNonWinning` exit and zero file-drawer suppression of `hyp-b1`. |
| `camp-rep-03` (`ext-bio-fold`) | `Auth: coord-3` (in `h-owner-3` grant); `Inv: inv-3`; `Ref: ref-5, ref-6` | `remit-c1` (`sealed-bio` excluded); `src-c1` `Read-Verified`; referee surfaced missed `src-c2` -> read to `Read-Verified` | `hyp-c1` (`Frozen`, `Structural Novelty`, `{Observed}`); beat `rival-c1` & ablation under `stat-c1`; `hold-chk-c1` on `hold-c1` (`Spent`, `Passed`, `stat-c1`); zero behavioral edit during repair | `pkt-c1` (evaluates `hyp-c1`) -> `ref-5: Repairable Defect` (unread `src-c2`), `ref-6: Accepted`; non-behavioral provenance repair -> `pkt-c2` (retains `pkt-c1` & open defect binding) -> `ref-5, ref-6` both `Accepted` | **Verified Discovery Candidate** (derives `{Observed}` from `hyp-c1`); `pkg-c1` + `repro-c1` delivered | Legal bounded non-behavioral repair across `1:N` packets: honestly missed prior art resolved without altering `Frozen` candidate or re-running spent holdout. |
| `camp-obs-04` (`rbeauchamp/acorn`) | `Auth: h-owner-1`; `Inv: inv-4`; `Ref: ref-7` | `remit-d1` (`sealed-acorn` excluded); predating `src-d1` `Read-Verified` | `hyp-d1` (`Open`, `Structural Novelty`, `{Assumed, Machine-Checked}`, non-trivial conjecture under disclosed assumption); deterministic formal analysis proved impossibility over admissible regime (`StatCtrl` unneeded; no dummy rival forced); holdout unspent | `pkt-d1` (evaluates `hyp-d1`; complete proof artifacts) -> `ref-7` `Accepted` | **Proved Obstruction or Negative Lesson** (derives `{Assumed, Machine-Checked}` from `hyp-d1`; verbatim `diag-d1`); `pkg-d1` + `repro-d1` | Obstruction-first deterministic proof campaign: `>= 1` referee, verbatim `Causal Diagnosis`, disclosed `Assumed` premise cleanly admitted alongside `Machine-Checked`, zero forced empirical holdout or dummy rival. |
| `camp-holdfail-05` (`ext-phys-sim`) | `Auth: h-owner-4`; `Inv: inv-5`; `Ref: ref-8` | `remit-e1` (`sealed-phys` excluded); predating `src-e1` `Read-Verified` | `hyp-e1` (`Frozen`, `Structural Novelty`, `{Falsified}`); beat `rival-e1` under `stat-e1`; `hold-chk-e1` on `hold-e1` (`Untouched -> Spent`, `Failed`, `stat-e1`); zero return to exploration | `pkt-e1` (evaluates `hyp-e1`; complete ledger + diagnostic evidence) -> `ref-8` `Accepted` | **Proved Obstruction or Negative Lesson** (derives `{Falsified}` from `hyp-e1`; verbatim `diag-e1`); `pkg-e1` + `repro-e1` (excludes confidential raw holdout payloads) | Failed holdout permanently retires `hold-e1`, never recycles into exploration, publishes negative diagnosis verbatim while protecting confidential holdout payloads. |
| `camp-base-06` (`ext-compiler-opt`) | `Auth: h-owner-5`; `Inv: inv-6`; `Ref: ref-9` | `remit-f1` (`sealed-opt` excluded); `src-f1` `Read-Verified` (rev-pinned) | `hyp-f1` (`Open`, `Prior-Art Adaptation`, `{Constructed, Observed}`); faithful conformance verified against `src-f1` with disclosed domain adaptations; holdout unspent | `pkt-f1` (evaluates `hyp-f1`; complete conformance ledger) -> `ref-9` `Accepted` | **Verified Prior-Art Baseline** (verifies `hyp-f1`, derives `{Constructed, Observed}`, grounded in `src-f1`); `pkg-f1` + `repro-f1` | Faithful baseline explicitly linked via `F_BaseHyp`, honestly classified with zero discovery credit (enforced by `⊗⊙`), demonstrating cross-domain generality. |

### Table B — Illegal Populations (Rejected by the Model)

| # | Attempted Fact Row / Transition | Exact ORM 2 / Lifecycle Constraint Violated |
| :-: | :--- | :--- |
| 1 | `Verified Discovery Candidate` certified with only `1` `Blind Review` (or `2` reviews by the same `Actor`) | Violates **`>= 2` `Accepted` reviews** on `Out_Disc` and **External Uniqueness `U1: (Referee Packet, Actor)`**. |
| 2 | `Verified Discovery Candidate` certified while a plausible predating source is `Unread`/`Abstract-Only`, OR omitted from `Campaign surveys Source` | Violates **Objective Zero-Unread Discovery Blocking Invariant** (domain-wide quantifier + auditable search scope + `Blind Referee` completeness check). |
| 3 | `Frozen Hypothesis` re-tested, new `Blind Holdout Sphere` minted over overlapping evaluation instances across campaigns, `HoldCheck` paired with `Holdout State = Untouched`, OR campaign returns to exploration (for this or any sibling hypothesis) after `Holdout State = Spent` | Violates **single-use `↔` on `Frozen Hypothesis` and `Blind Holdout Sphere`**, **Static Exhaustion Implication**, **cross-campaign underlying-instance disjointness & permanent retirement**, and **SM1b/SM1c irreversibility**. |
| 4 | During `RepairableDefect` after `Holdout State = Spent`, `Investigator` edits the behavior/parameters of `Frozen Hypothesis` while retaining the prior `Passed` `Holdout Result` | Violates **SM1d Frozen Behavioral Immutability** (behavioral edits invalidate prior holdout results). |
| 5 | `Referee Packet` omits failed exploratory runs (cherry-picking) OR includes unexecuted rankings, self-assessed confidence estimates, or persuasive framing alongside or embedded inside primary artifacts | Violates **Complete Unedited Campaign Evidence Ledger** and **Anti-Anchoring Invariant**. |
| 6 | `Investigator` selects/drops unfavorable `Blind Referees`, submits a verdict-only rubber-stamp review, swaps referees to bypass an open `Repairable Defect`, or lets `ref-2` read `ref-1`'s verdict before sealing | Violates **Independent Referee Assignment**, **Grounded Claim-to-Evidence Fresh-Context Audit**, **Persistent Open-Defect Binding**, and **Simultaneous Peer-Blind Unsealing**. |
| 7 | After a `Disqualifying Rejection`, campaign enters `RepairableDefect`, aborts to wash history, emits a `Handoff Package`, OR feeds the disqualifying critique to any repair or follow-on campaign's `Investigator` | Violates **SM1a Irreversible `TerminalHalt`** (strictly preempting `Aborted` and all exits, `0` `Handoff Package`) and **Cross-Campaign Zero Critique-Recycling Ban**. |
| 8 | Campaign enters `HandoffReady` with `2 Accepted` + `1` unsettled `Repairable Defect` on its final packet, OR after an earlier submitted packet in `Campaign submits Packet` received `Disqualifying Rejection` | Violates **Campaign Completion Invariant** (`0` unsettled `Repairable Defects` on `Outcome.Packet`; `0` `Disqualifying Rejections` across entire `Campaign submits Packet` history). |
| 9 | Any campaign activity mutates `Target Project` directly or indirectly (shared state or external target registries), runs target-owned adoption gates, or integrates artifacts into `Target Project` | Violates **Non-Mutating External Inspection** and **Pre-Adoption Boundary** (stopping strictly before Target Project adoption and integration). |
| 10 | Any run/agent accesses or side-channels a `Sealed Target Sphere`, OR `Campaign Remit` omits one of its `Target Project`'s `Sealed Target Spheres` | Violates **`Evaluation Sphere` `⊗⊙` disjointness**, **Default-Deny / Explicit-Allowlist Isolation**, and **`Remit excludes Sealed` Join Equality (`=`)**. |
| 11 | `Falsified` or `Unresolved` `Hypothesis` silently dropped in a single- or multi-hypothesis campaign without verbatim `Causal Diagnosis`, OR trivial/deliberately crippled hypothesis falsified to farm negative lessons | Violates **mandatory verbatim `Causal Diagnosis` on every `Falsified`/`Unresolved` `Hypothesis`** (`F_HypDiag`) and **Non-Triviality / Remit-Alignment Invariant**. |
| 12 | Faithful published adaptation, parameter retuning, algebraic reparameterization, variable renaming, trivial discretization, or inert stapled widget recorded as `Verified Discovery Candidate` | Violates **`Novelty Classification = Structural Novelty`** (with subtractive necessity) on `Out_Disc`. |
| 13 | Unattended automation starts/aborts a campaign, a non-directing `Actor` authorizes a campaign, `Campaign Remit` is vacuous, OR a `Delegated Coordinator` resolves genuine intent ambiguity or a **Permanent Two-Rule Human Floor** pause | Violates **Exclusive `Human Owner` Floor & Intent-Ambiguity Authority**, **`Human Owner directs Target` authority scope**, **`Unattended Automation` exclusion**, and **Non-Vacuous `Campaign Remit` Precondition**. |
| 14 | `Investigator` conducts a `Blind Review`, OR a second `Human Owner` directing the same `Target Project` acts as `Investigator` and resolves a pause or aborts their own failing campaign | Violates **Per-Campaign Role-Separation Join Exclusions** (`BlindReferee(C) ∩ Investigator(C) = ∅` and `AuthOrResolver(C) ∩ (Investigator(C) ∪ BlindReferee(C)) = ∅`). |
| 15 | `Research Campaign` targets `arda` itself (`Target Project = arda`) | Violates **External Non-Self-Improvement Exclusion (`TargetProject ≠ arda`)**. |
| 16 | `Prior-Art Source` marked `Read-Verified` without revision-pinned `Primary Provenance`, downgraded to `Abstract-Only`/`Unread`, OR v1 provenance reused for materially revised v2 | Violates **Mandatory `Primary Provenance` on `Read-Verified`** and **SM2 Revision-Pinned Monotonicity**. |
| 17 | Empirical/empirically comparative/heuristic `Verified Discovery Candidate` omits `One-Shot Blind Holdout Check` (`Passed`), omits matched-budget `Rival Steelman` + subtractive ablations, or omits `Statistical Error Control` | Violates **Conditional Mandatory Empirical Holdout (`Passed`)**, **Fair `Rival Steelman` Parity**, and **Mandatory `Statistical Error Control`**. |
| 18 | `Exploratory Run` or `HoldCheck` uses an `Evaluation Sphere` from another `Target Project`, `Referee Packet` bundles `Primary Evidence` or evaluates a `Hypothesis` from another campaign, `Out_Disc` certifies another campaign's `Frozen Hypothesis`/`HoldCheck`, OR `Out_Base` verifies another campaign's (or non-`Prior-Art Adaptation`) `Hypothesis` | Violates **Cross-Path Join Equality / Join Subset Constraints** anchoring `Evaluation Sphere`, `Rival Steelman`, `Primary Evidence`, `Referee Packet`, `Frozen Hypothesis`, `HoldCheck`, and `Out_Base -> Hyp`. |
| 19 | `Verified Discovery Candidate` certifies a `Frozen Hypothesis` carrying `Conjectured`, `Falsified`, or `Unresolved`, an `Observed`-only hypothesis attempts to bypass empirical holdout by claiming `Machine-Checked`, OR `Out_Disc` cites a `One-Shot Blind Holdout Check` with `Holdout Result = Failed` | Violates **Single-Authoritative `Epistemic Status` Derivation & Subtype Constraint** and **`Holdout Result = Passed`** requirement. |
| 20 | `Investigator` authors or mutates the `Evaluation Protocol` mid-campaign or switches estimands/stopping rules post-hoc | Violates **Frozen Independent `Evaluation Protocol`** and **Ex-Ante Protocol Pre-Registration**. |
| 21 | Public `Handoff Package` discloses confidential raw blind-holdout payloads in the open lab notebook | Violates **Confidential Holdout Non-Disclosure** and **Public-Custody Hygiene**. |
| 22 | `PausedForOwner` resumes by teleporting past confirmatory/review invariants straight to `HandoffReady` or unlocking a `Spent` `Blind Holdout Sphere` | Violates **Orthogonal SM1a/SM1b/SM1c/SM1d History Preservation** (pausing freezes SM1b/SM1c/SM1d states; resuming restores `Active` with `Holdout State = Spent` and open review bindings intact). |

---

## 5. Dynamic Lifecycle Rules (Orthogonal State Machines Over ORM States)

Every state below maps bijectively onto ORM 2 states in Sections 1–4 without prescribing any sequential execution topology: **SM1a** governs campaign-level `Campaign State`, **SM1b** governs Target-scoped irreversible `Holdout State` exhaustion across all campaigns, **SM1c** governs per-`Hypothesis` confirmation and archival, **SM1d** governs campaign-level `Referee Packet` & `Blind Review` rounds (explicitly linked via `Campaign submits Packet` and `Packet evaluates Hyp`), and **SM2** governs revision-pinned `Prior-Art Source` reading monotonicity.

### State Machine 1a — Research Campaign Lifecycle (Topology-Agnostic Authorization, Boundedness & Termination)

```mermaid
stateDiagram-v2
    [*] --> Active : Authorized Human Owner (or Delegated Coordinator inside Human Owner grant) provides non-vacuous Campaign Remit & frozen Evaluation Protocol (Target != arda; Sealed Target Spheres excluded under default-deny allowlist; unrequested or vacuous launch refused)

    Active --> Active : Any valid execution topology (parallel, sequential, continuous-graph, obstruction-first, evolutionary, human-AI hybrid) within Resource Cap, non-mutating inspection, Target-Boundary Non-Weakening, SM1b, SM1c, SM1d & SM2

    Active --> HandoffReady : Campaign Completion Invariant satisfied (SM1d Accepted on final complete-ledger Referee Packet; 0 Disqualifying Rejections across all submitted packets; >= 2 distinct referees for Discovery or >= 1 for Obstruction/Baseline with 0 unsettled Repairable Defects)

    Active --> TerminalHalt : Strictly preempts all exits on ANY SM1d Disqualified verdict (gaming, vacuity, hidden retuning, deliberate prior-art concealment, holdout contamination) OR detected holdout tampering, Sealed Target Sphere probing, or Target Project mutation

    note right of TerminalHalt
        Irreversible campaign halt:
        Zero retry, zero Handoff Package,
        zero recycling of disqualifying critiques
        into any repair or follow-on Investigator.
        Honest audit trace preserved.
    end note

    Active --> PausedForOwner : Records auditable pause ground (Ex-Ante Stop Trigger, Resource Cap exhaustion, concrete intent-ambiguity fork, explicit Human Owner request, or Permanent Two-Rule Human Floor; 0 Disqualifying Rejections)

    note right of PausedForOwner
        History-preserving pause:
        Freezes SM1b (Holdout State), SM1c, and SM1d
        states in place. Never skips confirmatory
        or review gates forward and never unlocks
        a Spent Blind Holdout Sphere.
    end note

    PausedForOwner --> TerminalHalt : Strictly preempts resume or abort if an assigned Blind Referee seals a Disqualifying Rejection while paused
    PausedForOwner --> Active : Explicit non-automated resolution (exclusively Human Owner for genuine intent ambiguity, Permanent Two-Rule Human Floor, sealed-sphere exclusions, or cap/scope expansion; never weakens guarantees; 0 Disqualifying Rejections)
    PausedForOwner --> Aborted : Explicit non-automated authorized abort or bounds/ambiguity expire unresolved (0 Disqualifying Rejections; fail closed)
    Active --> Aborted : Explicit non-automated Human Owner immediate abort (0 Disqualifying Rejections; fail closed)

    HandoffReady --> [*] : Reproducible Handoff Package delivered (stops strictly before Target Project adoption and integration)
    TerminalHalt --> [*] : Campaign permanently disqualified (audit record preserved)
    Aborted --> [*] : Closed cleanly without handoff (held work preserved; Target Project unmutated)
```

### State Machine 1b — Blind Holdout Sphere Exhaustion (Target-Scoped, Cross-Campaign Irreversible)

```mermaid
stateDiagram-v2
    [*] --> Untouched : Distinct Blind Holdout Sphere declared disjoint in underlying evaluation instances for Target Project

    Untouched --> Spent : Executed once by a single One-Shot Blind Holdout Check under Statistical Error Control (permanently retires underlying evaluation instances across ALL current and future campaigns; zero feedback bits to exploration)

    Spent --> Spent : Permanently retired across all campaigns (never re-allocated as exploratory or blind holdout)
```

### State Machine 1c — Per-Hypothesis Confirmation & Archival Lifecycle (Orthogonal to `Active <-> PausedForOwner`)

```mermaid
stateDiagram-v2
    [*] --> Open : Hypothesis addresses Research Question with Novelty Classification & honest Epistemic Status (runs on Exploratory Sphere; empirical/multi-hyp governed by Statistical Error Control)

    Open --> Frozen : Locks design, parameters & ex-ante protocol once (at most once per Hypothesis); clears fair Rival Steelman & subtractive ablation checks (where comparative) and 0 plausible predating Unread/Abstract-Only sources for Discovery

    Open --> ReadyForReview : Direct Obstruction/Negative Lesson (verbatim Causal Diagnosis) or Verified Prior-Art Baseline (Read-Verified conformance) enters campaign-level SM1d Referee Packet

    Open --> ArchivedNonWinning : Falsified or Unresolved sibling hypothesis in multi-hypothesis campaign records mandatory verbatim Causal Diagnosis bundled in campaign complete-ledger Referee Packet & Handoff Package

    Frozen --> ConfirmatoryChecked : Empirical/empirically comparative/heuristic discovery executes One-Shot Blind Holdout Check (spending Untouched holdout, yielding Passed or Failed); purely deductive formal discovery runs independent Machine-Checked universal proof check over externally pinned non-vacuous spec (yielding Proved or Failed)

    note right of ConfirmatoryChecked
        One-shot zero-bit boundary:
        Failed holdout NEVER returns to Open; zero bits of
        any Spent holdout result or causal diagnosis may
        enter exploratory search for this or any sibling
        hypothesis in the campaign. Failed formal check
        never un-freezes FrozenHyp (routes cleanly to
        ReadyForReview as Negative Lesson or ArchivedNonWinning).
    end note

    ConfirmatoryChecked --> ReadyForReview : Passed/Proved Discovery Candidate enters SM1d (>= 2 distinct assigned Blind Referees); Failed holdout or Failed formal proof authors verbatim Causal Diagnosis and enters SM1d as Proved Obstruction or Negative Lesson (>= 1 assigned Blind Referee)

    ConfirmatoryChecked --> ArchivedNonWinning : Non-winning checked sibling hypothesis (e.g., Failed formal proof with zero empirical holdout spent) records mandatory verbatim Causal Diagnosis in campaign complete-ledger packet while distinct sibling hypotheses continue

    ReadyForReview --> [*] : Evaluated by campaign-level SM1d Referee Packet(s)
    ArchivedNonWinning --> [*] : Verbatim Causal Diagnosis preserved in campaign ledger & Handoff Package
```

### State Machine 1d — Campaign-Level Referee Packet & Blind Review Lifecycle (Orthogonal to `Active <-> PausedForOwner`)

```mermaid
stateDiagram-v2
    [*] --> SealedForReview : Campaign submits complete-ledger primary-evidence-only Referee Packet evaluating 1..* ReadyForReview Hypothesis(es) (assigned peer-blind; simultaneous unsealing for multi-referee panels)

    SealedForReview --> Accepted : All assigned Blind Reviews Accepted (>= 2 distinct referees for Discovery, >= 1 for Obstruction/Baseline; 0 unsettled Repairable Defects; 0 campaign-history Disqualifying Rejections; enables Campaign HandoffReady in SM1a)

    SealedForReview --> RepairableDefect : >= 1 Repairable Defect & 0 Disqualifying Rejections within Resource Cap (open defects remain bound across rounds)

    note right of RepairableDefect
        If confirmatory holdout is Spent:
        ONLY non-behavioral repairs (provenance,
        documentation, packaging) or honest
        downgrade to Negative Lesson / Baseline.
        Behavioral edits invalidate prior holdout.
        Non-holdout Open baselines/obstructions may
        repair exploratory evidence before resubmission.
    end note

    RepairableDefect --> SealedForReview : Submits fresh complete-ledger primary-only Referee Packet resolving bound defects (all prior packets preserved in Campaign submits Packet)

    SealedForReview --> Disqualified : Any Blind Referee emits Disqualifying Rejection, immediately triggering Campaign TerminalHalt in SM1a
    RepairableDefect --> Disqualified : Detected contamination, tampering, or post-holdout behavioral evasion immediately triggers Campaign TerminalHalt in SM1a

    Accepted --> [*]
    Disqualified --> [*]
```

### State Machine 2 — Prior-Art Source Reading Lifecycle (Revision-Pinned Monotonic Provenance)

```mermaid
stateDiagram-v2
    [*] --> Unread : Revision-pinned Prior-Art Source identified in domain scope (including sources surfaced by independent Blind Referees; predating Unread blocks discovery as Unresolved)

    Unread --> AbstractOnly : Abstract, metadata, or secondary commentary inspected (still lacks full primary check; predating Abstract-Only blocks discovery as Unresolved)
    Unread --> ReadVerified : Direct inspection of full primary source for this exact revision bound to verifiable Primary Provenance

    AbstractOnly --> ReadVerified : Direct inspection of full primary source for this exact revision bound to verifiable Primary Provenance

    note right of AbstractOnly
        Strict revision-pinned monotonicity:
        Unreachable, inaccessible, or unverified sources
        remain Unread or AbstractOnly and hold
        overlapping novelty claims Unresolved.
        Materially revised editions enter as distinct
        Prior-Art Source entities starting at Unread.
    end note

    ReadVerified --> ReadVerified : Revision-pinned Primary Provenance remains verified and reusable across hypotheses and campaigns (never downgrades)
```
