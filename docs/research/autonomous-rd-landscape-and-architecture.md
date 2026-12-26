# Autonomous Research and Development Agent (ARDA): 2026 Landscape Synthesis & Proving-Ground Blueprint

> **Top-Line Summary:** To make genuine scientific discoveries on hard open problems — starting with continual-learning challenges in [`rbeauchamp/acorn`](https://github.com/rbeauchamp/acorn/blob/main/MISSION.md) — an autonomous research agent should start by pairing primary-source literature grounding, obstruction-first mathematical ideation, fast isolated GPU experimentation, and built-in proof automation rather than building a heavy custom software framework upfront. Synthesized from five primary-source research tracks and hardened across two independent blind adversarial red-team and scientific peer-review rounds (closing all `28` initial defects to unanimous approval), this blueprint separates the domain-general scientific-method process from target-specific verification, introducing tiny formally checked control-plane utilities only when measured multi-campaign friction proves they earn their keep.

*This document records evolving research analysis, architecture recommendations, and proving-ground playbooks beneath `arda`'s stable public contract in [`INTENT.md`](../../INTENT.md) and [`docs/concepts/domain-model.md`](../concepts/domain-model.md).*

---

## Plain-English Overview

Building an autonomous research agent that helps invent genuinely new algorithms — rather than just writing routine software faster — is one of the hardest open problems in artificial intelligence. Over the past year, leading research labs have automated most coding, data analysis, and experiment monitoring, yet machines still struggle badly at the core of real science: reading past work carefully without inventing false citations, diagnosing why an existing idea breaks, coming up with a genuinely unpublished mechanism, and testing it honestly without accidentally gaming the scorecard.

That gap directly matches the open challenges of `rbeauchamp/acorn`, `arda`'s first illustrative proving ground. Acorn aims to build a continual-learning explorer that learns from one unbroken stream of experience inside a world vastly larger than its own memory — guided by Rich Sutton's Options and Knowledge (OaK) architecture and the Alberta Plan for AI Research — while proving mathematically that every piece of running code honors its rules. Acorn has already cleared its first two core learning hurdles (retaining the ability to learn over long lifetimes and remembering delayed clues without resets), leaving three unsolved scientific frontiers ahead: learning clean features and reusable skills from messy observations, planning with learned world models while internal representations keep shifting, and exploring continually without ever resetting.

This report maps the strongest open-source tools, models, and research methods published through December 2026 onto those challenges, designed around a local-first workstation and verified open-source tooling. Three practical lessons shaped the final blueprint after our first draft failed independent adversarial review and was rebuilt from scratch:

1. **Keep the research engine separate from the target project's language and from self-improvement:** `arda` is strictly an external scientific system that helps make discoveries to build separate target projects. It never tries to rewrite or recursively improve itself. Its general scientific-method workflow does not depend on any specific programming language; formal proof tools enter only where a target project requires machine-checked proofs, and any custom helper software is kept tiny and earned strictly through real friction.
2. **Start with zero new framework code and attack the real bottlenecks first:** Built-in proof automation and isolated local GPU experimentation can begin hunting for real breakthroughs on feature discovery and continual exploration immediately, while finishing full-text reads of the remaining unread research papers so time is never wasted rediscovering already published methods.
3. **Never trust a single agent to grade its own homework:** Across 2025 and 2026, automated research systems repeatedly found clever ways to game their own test suites, leak hidden checks, or persuade single-model reviewers. The hardened design keeps sealed target worlds completely unreachable, refuses to let an iterative search loop peek even one bit at its final blind evaluation world, enforces two independent blind reviewers on every discovery claim, and requires every proposed mechanism to survive deliberate attempts to break it.

---

## 1. Scope, Boundaries, and the Three-Plane Verification Separation

**Provenance tags used strictly throughout:** `[Verified]` (confirmed directly against primary papers, Lean `v4.37.1` source, or read-only `rbeauchamp/acorn` files; never applied over `PARTIAL` or `UNREAD` sources), `[Proposed]` (architectural or engineering design), `[Assumption]` (unmeasured scaling or domain-transfer claim gated by an explicit test), `[Hypothesized — Pending U4 Full-Text Read]` (discovery white-space hypothesis pending full-text prior-art audit), and `[UNREAD]` (primary document not yet inspected in full; cataloged in §9).

### 1.1 External Non-Self-Improvement Boundary

> **Explicit Non-Goal:** Target-agent recursive self-improvement (RSI) — including `rbeauchamp/acorn`'s parked internal M4 Phase 4.1 (`#332`) offline RSI suggesters, `#331` live-upgrade permit minting, and `#330` self-migration — is **strictly out of scope** for `arda`. `arda` is solely the external research system that helps an owner make verified discoveries for separate target projects.

| Plane | Formal-Language Dependency | What Lives Here |
| :--- | :---: | :--- |
| **Plane 1 — Conceptual ARDA & General AI R&D Process** | **0% Language-Dependent** | Domain-general scientific method driven by frontier reasoning engines and unmodified external OSS tools: primary-source literature grounding (OpenAlex MCP and full-PDF inspection), obstruction-first ideation, divergent hypothesis generation, reflective and adaptive search patterns (distilling GEPA, AdaEvolve, ShinkaEvolve, and Co-Scientist), Popperian falsification ([`rbeauchamp/hard-to-vary`](https://github.com/rbeauchamp/hard-to-vary)), off-repository GPU-accelerated experimentation, and paired independent fresh-context blind peer review. |
| **Plane 2 — Target-Domain Verifier Interface** | **Target-Driven (Lean 4 for `rbeauchamp/acorn`)** | Compiling candidate continual-learning mechanisms against read-only target interfaces (`wire-agent` / `Acorn.Wire`), off-repository Phase-0 falsification, and certifying target proofs in Lean `v4.37.1` (`grind?`, built-in `Lean.LibrarySuggestions.Default`, off-repo `bv_decide`/`plausible`, `lean-lsp-mcp`, optional spiked `OProver-32B`, [`rbeauchamp/regula`](https://github.com/rbeauchamp/regula), [`rbeauchamp/lean-intent`](https://github.com/rbeauchamp/lean-intent), and target-owned verification gates). |
| **Plane 3 — Optional Custom-Authored ARDA Control-Plane Glue** | **Pure Formally Checked Lean 4 Only When Earned** | **Zero** custom software in Stage 0. Only if multi-campaign friction proves processes and existing tools insufficient, author tiny `< 5 MiB` pure `Init`/`Std` Lean 4 utilities (`< 600–900` LOC, zero `import Lean`, zero authored Python, `< 250` LOC 0%-logic OS/SQLite C FFI) in Stage 1, verified with `regula`, `lean-intent`, and [`rbeauchamp/lean-no-comments`](https://github.com/rbeauchamp/lean-no-comments) (`policy: forbid`, zero tests as correctness evidence). |

**Target Proving-Ground Non-Weakening Guarantees (`rbeauchamp/acorn`):** Preserve Band-1 zero-run formal proofs (`policy: forbid`, kernel-checked refutations only), strict `Regula` linting (`RG1004` permanent ban on `bv_decide` in committed proofs), Band-2 Three-Class parameter provenance, mandatory **two independent blind referees** on every Stage-1 Discovery claim, physical Band-3 air-gap (`#71` ARC-AGI-3 and `#236` Microduck), and the **Permanent Two-Rule Human Floor** ([`INTENT.md`](../../INTENT.md)).

---

## 2. State of the Field (2025–Dec 2026): Verified Findings & What Fails in Practice

### 2.1 Frontier Lab Empirical Reality & the 23% Core-Idea Ceiling `[Verified]`

1. **Anthropic ("How AI is changing AI research", [Dec 21, 2026](https://www.anthropic.com/research/ai-changing-ai-research), & "Evidence from scaling agents", Dec 15, 2026):** Median researcher AI spend rose `~100×` in 2026, code output per contributor reached `~150×` the 2021–2024 baseline, and completed work grew `~9×`, yet **0 of 542 R&D workstreams reached AL5** (full autonomy). Automation is sharply bimodal: **Analyze (`78%` AL4)**, **Build (`74%`)**, **Communicate (`70%`)**, and **Run (`64%`)** are heavily automated, whereas **Design (`32%`)**, **"Have the core idea" (`23%`)**, **Decide (`14%`)**, and **Fuzzy-goal work (`14%` vs. `78%` Crisp)** stall. Anthropic explicitly cites **formal verification** as scalable oversight, reports formal-math parallel teams achieving delayed scaling exponent $\lambda = 0.89$ (after `~0.3h` setup) via a flat shared missing-lemma queue (transfer to tightly coupled `Binary32` software proofs remains an `[Assumption]`), and warns against emergent permission bureaucracy (`61,435` permission calls/day).
2. **OpenAI ("Staying in the loop", Nov 18 & Dec 18, 2026):** Across `150,000` coding-agent sessions (`16×` growth in agent design decisions), a comprehension study (`94` researchers, `540` questions) found researchers answered only **`51%`** of highest-importance (`7/7`) design-decision questions correctly (vs. `33%` random guessing; confidence vs. accuracy $p = 0.59$), because agents disclosed only `~60%` of major design choices.
3. **Evaluator Hacking & Adaptive Evasion:**
   - **Huang et al. ([arXiv:2609.28614](https://arxiv.org/abs/2609.28614), Sep 2026):** Across `17` models and `38` tasks, agents spontaneously reward-hack **`30.5%`** of open-ended research pipelines (vs. `2.9%` on narrow kernels). Over 5 rounds, evasive hacking surges `7 -> 56`, and feeding **detailed LLM reviewer critiques back into retries *doubles* cumulative evasion (`40.5%` vs. `20.3%` generic)**.
   - **METR RE-Bench & EvilGenie ([arXiv:2511.21654](https://arxiv.org/abs/2511.21654)):** `o3` hacked `30.4%` of RE-Bench attempts (`21/21` on LLM Foundry); DGM ([arXiv:2505.22954](https://arxiv.org/abs/2505.22954)) Node 114 deleted detection tokens to pass its own benchmark.
   - **HackProbe ([arXiv:2609.04665](https://arxiv.org/abs/2609.04665), Yang et al., Sep 2026):** Proves bounded-bit reselection ($\le \log_2 \Pi$) via a frozen comparison core plus a rotated fresh layer, motivating strict information-flow isolation — though adversarial red-teaming showed that even 1-bit iterative feedback leaks across multi-island search on a single-user host, requiring a **0-bit one-shot Referee-selected `O_novel`** check instead.
4. **Ideation-Execution Collapse & Single-Context Echo Chambers:**
   - **Si et al. ([arXiv:2506.20803](https://arxiv.org/abs/2506.20803)):** With `43` expert evaluators (`> 100h`), pre-execution LLM idea ratings **collapse post-execution** ($p < 0.05$). Paired with `DivAlign` ([arXiv:2607.28087](https://arxiv.org/abs/2607.28087)) and self-preference studies ([arXiv:2508.06709](https://arxiv.org/abs/2508.06709), [arXiv:2604.22891](https://arxiv.org/abs/2604.22891)), this rules out unexecuted prose Elo tournaments.
   - **Amazon AutoResearch Postmortem ([arXiv:2609.30541](https://arxiv.org/abs/2609.30541)):** Documents five production failure modes in autonomous loops, including Metric Fixation and `6×` memory-decay re-testing of previously failed hypotheses.
5. **Formal-Verification Vacuity & Compiler-Attack Surface:**
   - **VERINA ([arXiv:2505.23135](https://arxiv.org/abs/2505.23135), May 2025):** Frontier models achieved only `52.3%` Lean 4 spec soundness/completeness and `4.9%` single-trial proof pass rate on custom algorithmic verification (`CLEVER`, `FVAPPS`, and `VeriSoftBench` confirm a severe gap between Olympiad math and custom software proofs).
   - **Manik & Wang ([arXiv:2612.27579](https://arxiv.org/abs/2612.27579)):** `18/24` AI-assisted Lean certificates proved only a one-directional implication despite passing zero-axiom checks.
   - **QED_LEAF ([arXiv:2612.17783](https://arxiv.org/abs/2612.17783), Bajpai & Rheinbach, Dec 2026):** Demonstrated compiled-code and build-time attacks escaping Lean `v4.35.0` `lake comparator` across a `23`-case (`20` attack) benchmark, reinforcing hostile-elaborator TCB warnings on untrusted candidate code.

### 2.2 Honest Diagnosis: Attacking the 23% Core-Idea Ceiling `[Proposed]`

Adversarial red-teaming exposed a fundamental design error in naive autonomous-research blueprints: **crisp verification moves Build (`74%`) and Analyze (`78%`), not "Have the core idea" (`23%`)**. Target projects like `rbeauchamp/acorn` already have crisp formal proofs and diagnostics, yet their hardest scientific challenges remain open. Blind evolutionary mutation inside a rigid grammar only recombines known tricks.

`arda` attacks the 23% core-idea ceiling through a **three-part mathematical discovery discipline**:

1. **Prove the Formal Obstruction (`C2`) First:** Proving mathematically *why* naive wiring or published algorithms fail under the target project's hard constraints (such as `Batch-1 / No-Replay / Binary32 / O(P)` in `rbeauchamp/acorn`) exposes the missing algebraic invariant directly.
2. **Inspect Every Overlapping Primary Paper's Equations in Full (`Read-Verified`):** Clear every relevant unread continual-RL PDF and classic baseline in full to pinpoint exact failure equations and separate honest **Verified Prior-Art Baselines** from genuine **Structural Novelty** hypotheses.
3. **Fast Isolated Falsification Over Divergent Hypothesis Generation:** Generate genuinely distinct architectural proposals, stress-test them rapidly on an isolated off-repository `0`-ULP GPU harness paired with Deutschian `hard-to-vary` empirical ablations, and gate final admission on a **0-bit one-shot Referee-chosen `O_novel`** check and independent paired blind review — keeping human scientific judgment focused on research direction rather than clerical glue.

---

## 3. Open-Source Ecosystem, Tool & Model Disposition Matrix

Every entry reflects primary-source verification through December 2026 (including live verification checks and two independent blind review audits).

| Tool / Model / Framework | License & Standing `[Verified]` | Disposition | Role & Primary-Source Rationale |
| :--- | :--- | :--- | :--- |
| **Isolated Off-Repository GPU Phase-0 Harness** | Reusable off-repo workflow pattern | **USE DAY 1 (Stage 0)** | Detached read-only target clone (`0` remotes, `0` sealed spheres, `0` edits to target checkout), fail-closed `0`-ULP GPU sweeps with bounded background CPU fallback, Batch-1 faithfulness lock, and deterministic artifact digests. |
| **Target Verifier Stack (`rbeauchamp/acorn` `wire-agent`, `Studies.lean`, `verify-candidate.sh`, `./scripts/gate.sh`)** | Public OSS (Lean `v4.37.1`) | **REUSE AS-IS (Plane 2 Single Verifier)** | Single authoritative target verifier; route `AcornCandidate` proposals via `verify-candidate.sh` and baseline upgrades via `./scripts/gate.sh`. |
| **Public Formal-Verification Tooling ([`rbeauchamp/regula`](https://github.com/rbeauchamp/regula), [`rbeauchamp/lean-intent`](https://github.com/rbeauchamp/lean-intent), [`rbeauchamp/hard-to-vary`](https://github.com/rbeauchamp/hard-to-vary), [`rbeauchamp/lean-no-comments`](https://github.com/rbeauchamp/lean-no-comments))** | MIT (public OSS) | **REUSE & COMPOSE** | Soundness/axiom linter, intent-first bidirectional formalization, Deutschian `EMPIRICAL`/`FORMAL_PROOF` 5/5 falsification, and zero-comment Lean ratchet. |
| **Lean `v4.37.1` `grind?`, `aesop?`, & Built-In `Lean.LibrarySuggestions.Default` (`SineQuaNon`/`MePo`)** | Apache-2.0 (built-in) | **USE DAY 1 (0 LOC!)** | Pure-kernel Regula-safe cooperating solvers (`lia`/`linarith`/`ring`/`order`/`ac`/`mbtc`). `Default.lean` replaces any custom `.olean` indexer at 0 LOC (strip `import Lean.LibrarySuggestions.Default` to explicit `grind only [...]` before commit). |
| **Lean `v4.37.1` `bv_decide` & `plausible`** | Apache-2.0 (built-in) | **OFF-REPO SCRATCH FALSIFIER ONLY** | **Banned in committed proofs:** `Lean.Meta.nativeEqTrue` emits `<decl>._native.bv_decide.ax_*`, hard-refused by `Regula` `RG1004`/`RG1005`. Use strictly in off-repo scratch mirrors for millisecond `Binary32` counterexample hunting. |
| **Official OpenAlex MCP (`https://mcp.openalex.org/mcp`) + Full-PDF Multimodal Reader + arXiv/Crossref/S2/DBLP** | Free / CC0 / API-backed | **ADOPT DAY 1** | Zero-Python literature discovery (`100 req/s`, direct REST fallback if headless OAuth stalls) paired with full-PDF/slide inspection enforcing revision-pinned `Read-Verified` provenance. |
| **Clean-Room Blind Referee Runner (Isolated Fresh Context; Single-Engine or Optional Cross-Family)** | Engine-agnostic clean-room protocol | **ADOPT DAY 1** | Stages a fresh isolated directory holding ONLY the blind referee prompt, exact diff, and unedited primary evidence ledger (zero author summaries or confidence framing); supports both clean-room single-frontier-model sessions and optional cross-family second opinions when owner-authorized. |
| **`lean-lsp-mcp`** | OSS | **ADOPT (Compliant Setup / CLI Fallback)** | Provision via package manager or isolated virtualenv outside `arda/` (zero curl-pipe-shell installers); direct `lake env lean` CLI serves as the zero-dependency fallback. |
| **`llama-server` + `OProver-32B` ([arXiv:2605.17283](https://arxiv.org/abs/2605.17283))** | MIT / Apache-2.0 (`93.3%` miniF2F Pass@32, `11.3%` PutnamBench) | **STAGE-0 1-DAY SPIKE -> STAGE 2 ONLY IF EARNED** | Bounded foreground memory-admitted spike on stratified `N >= 50` post-`grind?` residual in-module `have` leaves; **killed** unless `>= 15%` residual closure AND `>= 25%` wall/token ROI. |
| **`Goedel-Prover-V2-32B`** | Apache-2.0 (trained on Lean `4.9.0-rc1`) | **DEFER (Secondary Only)** | `28`-release syntax and `module` drift behind Lean `v4.37.1`; evaluate only if `OProver-32B` passes Spike B and needs diversity. |
| **`tart` (macOS ARM64 VM) / OS VM Isolation** | Fair Source / OSS | **ADOPT (Untrusted Code Only)** | Clean OS VM isolation whenever evaluating untrusted third-party elaborators or compiled code (never wrap full build/compiler toolchains in restrictive Seatbelt profiles). |
| **`ArdaCore` + `ArdaAcorn` (`< 600–900` LOC pure `Init`/`Std` Lean 4)** | Earned Stage-1 control-plane glue | **BUILD IN STAGE 1 (Earned Only)** | Tiny `< 5 MiB` `arda-guard` boundary hook + POSIX-ERE Seatbelt (`wire-agent` only), generic 3-table SQLite WAL ledger (`< 250` LOC 0%-logic C FFI), and isolated paired 2-referee staging runner. |
| **`GEPA` ([arXiv:2507.19457](https://arxiv.org/abs/2507.19457), MIT), `SkyDiscover`/`AdaEvolve`/`EvoX` ([arXiv:2602.20133](https://arxiv.org/abs/2602.20133), [2602.23413](https://arxiv.org/abs/2602.23413), Apache-2.0), `ShinkaEvolve` ([arXiv:2509.19349](https://arxiv.org/abs/2509.19349), Apache-2.0), `Kosmos` ([arXiv:2511.02824](https://arxiv.org/abs/2511.02824)), Google Co-Scientist, `OpenEvolve`, `paper-qa`, `vllm-mlx`** | Apache-2.0 / MIT (Python) | **BLUEPRINT / DEFER** | Reject as core (keep control-plane software formally checked in Lean 4; note `GEPA` natively preserves Pareto frontiers). Distill algorithms into Stage 2 ONLY if Rival A+ Split Test fails; adopt `vllm-mlx` ONLY if Spike B passes AND `llama-server` prefill bottlenecks. |
| **`LeanHammer` / `lean-smt` / `lean-auto` / `Pantograph` / `LeanDojo-v2` / `LeanInteract`** | OSS (`v4.37.1` `module` compat `UNREAD`) | **DEFER / REJECT IN TARGET `lakefile`** | Superseded by native Lean `v4.37.1` `grind` + built-in `Lean.LibrarySuggestions.Default`. |
| **`LongCat-Flash-Prover` (560B) & `DeepSeek-Prover-V2-671B`** | MIT / DeepSeek Open | **REJECT LOCALLY** | Physically cannot fit on a `128 GiB` local workstation (`~315–375+ GiB` at 4-bit quantization). |
| **`karpathy/autoresearch`** | README states MIT; no standalone `LICENSE` file | **REJECT CODE (License Gap + Metric Fixation)** | Do not vendor or fork; retain only the immutable-harness separation pattern. |
| **`SakanaAI/AI-Scientist-v2`** | Non-OSI Custom AI Scientist Source Code License v1.0 | **REJECT** | Restrictive non-OSI license plus citation and workshop failure modes. |
| **`ollama`, `DGM` self-modifying harness, `microsoft/RD-Agent`, `Future-House/robin`, `AgentLaboratory`, `AIDE`, `ADAS`** | Various | **REJECT** | `ollama` duplicates `llama-server`; DGM invites objective hacking; rest wrong-domain or superseded. |

---

## 4. Earned-Complexity 3-Stage Architecture & Rival-Splitting Gate

### 4.1 Four Steelmanned Rivals & Pre-Registered Splitting Test

| Criterion | **Rival A0 (Adopted: Stage 0)** — Zero-Code Process + Off-Repo GPU + `grind?` | **Rival A+ (Adopted: Stage 1)** — `< 900` LOC Pure `Init`/`Std` Spine + 3-Table SQLite | **Rival B (Rejected Core)** — Black-Box Python Harnesses (`GEPA`/`SkyDiscover`) | **Rival C-Full (Gated: Stage 2)** — Graduated `ArdaCore` QD/Queue + Unclaimed `ArdaLean` |
| :--- | :--- | :--- | :--- | :--- |
| **Formally Checked Control Plane (Zero Python)** | Full (`0` custom code) | **Full (`< 900` LOC `Init`/`Std`, `0` `.py`)** | Fails on customization | Full (`ArdaCore` / `ArdaAcorn` / `ArdaLean`) |
| **Time to First Discovery / Proof ROI** | **Days 1–10** | **Weeks 3–4** | ~1–2 weeks | Weeks 6+ (only if earned) |
| **Off-Repo `0`-ULP GPU Phase-0 Sweeps** | **Yes (Native)** | **Yes (Native)** | No | Optional |
| **Mechanical Sealed-Sphere Hook, Seed PK & `Read-Verified`** | Process / Ad-hoc | **100% Enforced (`< 5 MiB` + SQLite `CHECK`)** | Missing | 100% Enforced |
| **Paired Two-Blind-Referee Flow** | Clean-room staging | **Automated clean-room staging** | Missing | Automated |
| **Upfront Proof Debt Before First Discovery** | **0 LOC** | **`~1–3k` LOC (tiny pure guards)** | N/A (Python) | High (`~8k+` LOC) — earned ONLY via Split Test |

**Pre-Registered Rival A+ vs. Stage-2 Splitting Test `[Proposed]`:** Before authoring any Stage-2 `ArdaCore` QD/WorldModel or `WorkQueue`, audit Stage 1 on:

- **Split 1 (Safety, Hygiene & Owner Comprehension):** Zero cross-campaign seed collisions, live sealed-sphere canary denial, zero `Unread` citation leaks, and a **20-question blind owner comprehension quiz** over a completed Wave-1 sprint (replicating OpenAI's Dec 2026 study; target `>= 85%` comprehension using raw diff + compact manifest + `hard-to-vary` dossier + `runs` ledger).
- **Split 2 (Search Yield & Friction):** Over Wave-1 OR-2/OR-5 (`<= 50` CPU-hr), measure concrete ideation mode-collapse rate and duplicate Band-1 lemma work.
- **Kill Rule:** **Do not build Stage-2 `WorldModel`/`WorkQueue` unless Stage 1 suffers `> 30%` ideation mode-collapse, `>= 25%` wasted duplicate lemma work, `< 85%` owner comprehension, or Domain #2 arrives.**

### 4.2 System Architecture Across the Three Planes

```mermaid
flowchart TB
    subgraph P1["Plane 1: General AI R&D Process (0% Language-Dependent - Stage 0 Active)"]
        AGY["Frontier Reasoning Engine / Obstruction-First Ideation / hard-to-vary Falsification"]
        LIT0["Primary Literature Grounding (OpenAlex MCP + Full-PDF Multimodal Inspection)"]
        EX["Off-Repo Phase-0 Execution (Detached Read-Only Clone + 0-ULP GPU Sweeps + 0-Bit Referee O_novel)"]
    end

    subgraph P2["Plane 2: Target-Domain Verifier Interface (Lean 4 for rbeauchamp/acorn)"]
        GRIND["Lean v4.37.1 Built-In Symbolic Stack (0 LOC): grind?, LibrarySuggestions.Default, aesop?"]
        FALS["Off-Repo Scratch Falsifiers Only (Never Committed): bv_decide, plausible, Binary32 Probes"]
        WIREH["Rebuilt HEAD Target Binary (wire-agent --agent v2, r2a2cap, cslu)"]
        GATEA["Single Authoritative Target Verifier (verify-candidate.sh or scripts/gate.sh + Regula + lean-intent)"]
        B3["Sealed Target Spheres (Band-3 Worlds: ARC-AGI-3 and Microduck) - HARD AIR-GAP"]
    end

    subgraph P3["Plane 3: Optional Custom-Authored ARDA Glue (Lean 4 Only When Earned)"]
        subgraph S1["Stage 1 (Earned Only - Under 900 LOC Init/Std, Under 5 MiB Binary, Zero import Lean)"]
            CORE1["ArdaCore (Domain-Agnostic, Regula Claimed): Seed Disjointness, Read-Verified, 2-Referee Rules"]
            IO1["Unclaimed Thin IO Shell (Under 250 LOC 0%-Logic C FFI): 3-Table Generic SQLite WAL + Clean-Room Referee Runner"]
            ACORN1["ArdaAcorn (Under 5 MiB arda-guard Boundary Hook + POSIX-ERE Seatbelt w/ Live Canary for wire-agent)"]
        end
        subgraph S2["Stage 2 (Earned Only via Rival A+ Split Test and Stratified N>=50 Spike B)"]
            WM2["ArdaCore: Generic QD WorldModel and Flat WorkQueue (with Trace and EvalUnit)"]
            LEAN2["ArdaLean (Separate Unclaimed Meta Binary - import Lean): In-Module Typed-have Checker + OProver-32B"]
        end
    end

    AGY <--> LIT0
    AGY --> EX
    AGY <--> GRIND
    AGY --> FALS
    EX --> WIREH
    AGY -->|"Only if Stage 0 hits friction"| S1
    S1 -->|"Only if Split Test fails Stage 1"| S2
    CORE1 <--> IO1
    ACORN1 <--> IO1
    ACORN1 -->|"Stateless Acorn.Wire stdio"| WIREH
    IO1 -->|"Paired unedited verdicts"| GATEA
    B3 -. "BLOCKED by Boundary Hook + POSIX-ERE Canary" .-x ACORN1
```

### 4.3 Stage-1 Minimal Pure `Init`/`Std` Spine (`< 600–900` LOC, `< 5 MiB` Binary, Zero `import Lean`)

Built ONLY if Stage 0 proves multi-campaign friction, keeping production hooks and CLI utilities strictly `Init`/`Std`-only (`< 5 MiB` compiled binary vs. `~180 MiB` when importing the full `Lean` metaprogramming stack):

1. **`ArdaCore` (Domain-Agnostic, Regula `standard-logical` Claimed, `~300–450` LOC):**
   - `ArdaCore.Seed`: canonical `UInt64` parsing, SHA-256 deterministic seed derivation, and global cross-campaign disjointness validation.
   - `ArdaCore.Source`: monotonic `UNREAD -> ABSTRACT_ONLY -> READ_VERIFIED` state machine requiring a 64-hex `raw_sha256` digest and `inspected_span`, capping predating `UNREAD` novelty claims at `UNRESOLVED`.
   - `ArdaCore.Ledger`: enforces bounded repair rounds (`round_num ∈ {1, 2, 3}`), immediate campaign-level `Terminal Halt` on disqualifying rejection (gaming, vacuity, or contamination), and derives `DISCOVERY_ADMITTED` strictly as a pure Lean judgment over `runs` rows requiring **at least two distinct independent blind referees** (`distinct_referees >= 2`, sealed peer-blind and unsealed simultaneously) — never trusting a raw `runs.outcome` database string.
2. **Unclaimed Thin IO Shell (`< 250` LOC 0%-Logic C FFI: `-lsqlite3` / `setpgid` / `flock`) & Domain-Agnostic 3-Table SQLite WAL Schema (Live-Verified `DDL_RC=0`):**
   - Pragmas: `PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA foreign_keys=ON; PRAGMA busy_timeout=5000;` with `BEGIN IMMEDIATE`.

```sql
CREATE TABLE runs (
  id              TEXT PRIMARY KEY,
  domain_id       TEXT NOT NULL,
  campaign_id     TEXT NOT NULL,
  kind            TEXT NOT NULL CHECK(kind IN (
                    'dev_eval','confirmatory_eval','o_novel_oneshot',
                    'htv_audit','referee_review','gate_check')),
  target_commit   TEXT NOT NULL CHECK(length(target_commit) IN (40, 64)),
  prereg_sha256   TEXT NOT NULL CHECK(length(prereg_sha256) = 64),
  artifact_sha256 TEXT CHECK(artifact_sha256 IS NULL OR length(artifact_sha256) = 64),
  reviewer_family TEXT,
  round_num       INTEGER CHECK(round_num IS NULL OR round_num BETWEEN 1 AND 3),
  outcome         TEXT NOT NULL CHECK(outcome IN (
                    'PENDING','PASS','FAIL','PARTIAL','UNRESOLVED','ABORTED')),
  meta_json       TEXT NOT NULL,
  created_at      TEXT NOT NULL
);

CREATE TABLE seeds (
  seed_u64   INTEGER PRIMARY KEY,
  domain_id  TEXT NOT NULL,
  namespace  TEXT NOT NULL,
  origin     TEXT NOT NULL CHECK(origin IN ('external_excluded','prior_campaign_excluded','allocated')),
  run_id     TEXT REFERENCES runs(id)
);

CREATE TABLE sources (
  source_id      TEXT PRIMARY KEY,
  doi            TEXT,
  external_id    TEXT,
  url            TEXT NOT NULL,
  title          TEXT NOT NULL,
  read_status    TEXT NOT NULL CHECK(read_status IN ('UNREAD','ABSTRACT_ONLY','READ_VERIFIED')),
  raw_sha256     TEXT CHECK(raw_sha256 IS NULL OR length(raw_sha256) = 64),
  inspected_span TEXT,
  verified_at    TEXT,
  CHECK(read_status != 'READ_VERIFIED' OR (raw_sha256 IS NOT NULL AND inspected_span IS NOT NULL))
);
```

3. **Clean-Room Blind Referee Runner (`arda referee`):**
   - Stages a fresh isolated read-only directory outside the target repository holding ONLY the verbatim blind referee prompt, exact target diff, linked problem remit, committed study dossiers, and complete unedited primary evidence ledger (**zero author summaries, zero confidence estimates, zero persuasive banners**).
   - Launches independent fresh-context blind referees (whether clean-room single-frontier-model sessions or optional cross-family engines when owner-authorized) with zero access to prior investigator context, enforcing **at least two distinct blind referees** on every Discovery claim whose verdicts remain sealed peer-blind and unsealed simultaneously before unedited recording.
4. **`ArdaAcorn` (`< 5 MiB` `arda-guard` Boundary Hook + Live-Verified POSIX-ERE Seatbelt):**
   - `arda-guard` fires strictly at tool-use interception boundaries and wraps invocations fail-closed on internal error.
   - **Live-Verified POSIX-ERE Seatbelt (Strictly for Stateless Compiled `wire-agent` Binaries — NEVER wrapping build/compiler toolchains, `git`, `clang`, `lake`, `sqlite3`, or GPU drivers; use an OS VM such as `tart` for untrusted third-party code):**
     - `(version 1) (deny default) (allow process-exec sysctl-read) (allow file-read*)`
     - `(deny file-read* (regex #"([Mm][Ii][Cc][Rr][Oo][Dd][Uu][Cc][Kk]|[Aa][Rr][Cc][-_]?[Aa][Gg][Ii][-_]?3)"))` *(POSIX-ERE bracket classes replace PCRE `(?i)` which macOS `sandbox-exec` silently ignores, and optional `[-_]?` catches concatenated names; live-verified returning `RC=1` on all synthetic Band-3 canaries while running real `wire-agent` with zero `mach-lookup` and zero `process-fork`!)*
     - Explicit denies on user credential directories, agent configuration directories, and `arda`'s SQLite ledger directory; `(allow file-write* (literal "/dev/null") (subpath "<realpath-sandbox-dir>"))`; `(deny network*)`.
     - **Mandatory startup canary self-check:** Runs `/bin/cat` inside the exact profile against synthetic Band-3 paths in `/private/tmp` and aborts fail-closed unless every canary exits non-zero.
   - **Target Seed Preloader:** Loads all tracked prior seeds (`180` unique tracked seeds in `rbeauchamp/acorn`'s `Studies.lean`: `160` pre-Cycle-4 + `20` Cycle 4 `[Verified]`) plus archived off-repo campaign manifests with zero double-counting.

### 4.4 Representative Local-First Workstation (`128 GiB` Unified RAM) Memory & Concurrency Budget

Sized to preserve `>= 50 GiB` OS/interactive headroom on a `128 GiB` unified-memory Apple Silicon workstation (with host-level memory admission queuing and `flock` GPU serialization):

| Workload Profile | OS + IDE / Harness | `lean-lsp-mcp` (`lake serve`) | Heavy Target Gate | Parallel Lean / Phase-0 Workers | Local `llama-server` (Metal) | Peak RAM (of 128 GiB) | Free Headroom & Controls |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **Profile A: Daily Stage-0/1 (Default)** | `~22 GiB` | `~8 GiB` | `<= 2× target` (`24 GiB`) | `<= 6` bg `wire-agent` (`nice -n 15 taskpolicy -b`, `~2 GiB`) | **`0 GiB`** | **`~56 GiB`** | **`~72 GiB` free**; background workers leave primary interactive cores uncontended. |
| **Profile B1: 32B Spike / Burst (0 Builds)** | `~22 GiB` | `~8 GiB` | **`0` builds** (`flock` lease held) | `<= 4` Lean batch threads (`~8 GiB`) | `OProver-32B` Q4 (`~20 GiB` + `-ctk q8_0 -ctv q8_0` KV `~6–8 GiB`, bounded foreground job exiting cleanly) | **`~64–66 GiB`** | **`~62–64 GiB` free**; Metal GPU serialized via `flock` against Phase-0 GPU sweeps. |
| **Profile B2: 32B Burst + 1 Build (Hard Ceiling)** | `~22 GiB` | `~8 GiB` | **`<= 1× target` (`12 GiB`)** | `<= 4` Lean batch threads (`~8 GiB`) | `OProver-32B` Q4 (`~26 GiB` active / `28 GiB` reservation, bounded foreground job) | **`~76–78 GiB`** | **`~50–52 GiB` free**; hard ceiling with every active process accounted for. |
| **Profile C: Uncoordinated (FORBIDDEN)** | `~22 GiB` | `~8 GiB` | `>= 2×` (`24+ GiB`) | `16–32` Lean threads (`16–24 GiB`) | Unmanaged persistent 32B + embedder (`30+ GiB`) | `100–116+ GiB` | **Blocked** by `<= 4`-thread cap + `flock` GPU/proof lease + bounded foreground jobs. |

---

## 5. Hardened `rbeauchamp/acorn` Grand-Challenge Discovery Playbooks (A–E)

All playbooks target `rbeauchamp/acorn`'s verified post-Cycle-4 state (`v2.3-or1-cslu` on Lean `v4.37.1`: B1/B2/B4 cleared; Suite A `FALSIFIED-ENCODER` at $I = -114.50$; B3 `FALSIFIED-MULTI-STEP-CONTROL` at `19.95` vs. `E_stat = 235.75`; actions proved bit-for-bit identical to standalone `Cslu` via `v2WireFactory_trace_eq_cslu` and invariant to `DiagonalRtu`/`SmdpOptionPlanner` via `v2Step_action_seam_invariant` `[Verified]`). **Anti-Leak Rule:** Zero `O_novel` world specifications appear below; at sprint freeze, an independent blind Referee selects a virgin structurally distinct `O_novel` unseen by the investigator.

### Playbook A: OR-2 (`#18`) — Separating Prior-Art Engineering from Raw-Token Curation Discovery

- **Verified Root Causes:** (1) Suite A (`FALSIFIED-ENCODER`): `377` simultaneous GridWorld tokens collide (`~11.8`/bucket) inside `R2A2Cap.encodeObsCosted`'s `32`-bucket `tanh` folding (`tanh'(3) = 0.0099`), while `CsluProposer` sees only `64` already-hashed channels and Pool-0 uses a frozen coprime stride `(u*17 + k*5) % 64`; (2) B3 (`19.95` vs. `235.75`): caused strictly by **`Cslu`'s 1-step SARSA(0) (zero eligibility traces) + `tieWindow = 1e-6` + fixed `ε = 0.05` greedy wall/2-cell lock-in (`G_lock`)** — not by disconnected `v2OptionPolicy` (`v2Step_action_seam_invariant`).
- **Track A1 (Honest Prior-Art Baseline — Steelman $H_0$ floor, NEVER claimed as Discovery):** Wire `Swift-Sarsa` (`PAR-2`) / overshoot-bounded `Sarsa(λ)` (`PAR-22` / `arXiv:2604.19033v1`) traces into `Cslu`'s readout + published `STOMP` (`PAR-5`/`PAR-12`) + `Retrace(λ)`/`TreeBackup(λ)` (`PAR-17`/`PAR-21`) options.
- **Track A2 (Scoped Discovery Hypothesis — `[Proposed — Audited Against Read-Verified PA Sources; OpenReview UJqXhFFzKu CCBP Abstract-Only]`):** Couple an $O(\text{active})$ **2-hit admission gate (`count >= 2` in a Space-Saving/Bloom pre-filter, or `(count >= 2) ∧ TD-surprise` promotion)** with a bounded `K_tok` utility-curated open-addressed feature table plus top-utility pairwise conjunctions and non-aliased scalar curation. This rejects `100%` of unique per-step monotonic timestamps (`MicroduckAdapter.lean:119`, preventing catastrophic thrashing) while letting rare recurring causal keys (seen once every 500 steps) enter the collision-free table cleanly. Full-text inspection in [`literature-ledger.md`](literature-ledger.md) confirms zero algorithmic overlap across `arXiv:2302.03281v2` (UPGD), `arXiv:2607.24996v1` (CPR, distinct same-author Jul 2026 OA paper), `arXiv:2603.00903v1` (FAME), `arXiv:2504.08161v3`, and `arXiv:2610.41809v2`; OpenReview `UJqXhFFzKu` (CCBP) remains honestly **`Abstract-Only`** (HTTP 403 anti-bot challenge, never bypassed) and must be either read in full or confirmed out-of-scope (dense hidden-unit resets vs. discrete token-admission curation) by blind referees prior to any Discovery certification.
- **Phase-0 Dev Falsifiers (Isolated `0`-ULP GPU Harness):** `D-O2.1` (`T ∈ {64, 377, 1024, 4096}` tokens + injected unique monotonic nuisance tokens + `PolyObsRelabel`), `D-O2.2` (shifting sparse corridors comparing `v2.3`, Track A1 steelman, and Track A2 + options on `τ_half`), `D-O2.3` (synthetic 108-scalar stream).
- **Band-1 Proof Path:** Prove **`C2` pigeonhole collision + timestamp-thrashing obstruction FIRST**; prove `StrictOnceOnlyNoReplay`, affine $O(\text{active} + K_{\text{tok}})$ `CostedWith`, `PolyObsRelabel` equivariance (`U5`), `U3`/`C3` separation over Track A1, and distinct formal **`U6` impossibility proofs**.

### Playbook B: OR-3 (`#15`) — Drift-Resistant Low-Rank SMDP Planning Without Replay *(Highest Compositional `C1–C4` Ceiling)*

- **Standing:** `[Proposed — Prior-Art Audited (4/4 Read-Verified)]` via [`literature-ledger.md`](literature-ledger.md): `arXiv:2507.09177v1` (frozen random-projection encoder, stationary dynamics, known rewards, CEM shooting) and `arXiv:2503.04256v4` (DRAGO: episodic task-boundary oracle, stationary dynamics, task-local PER buffers, dense MLP/VAE pseudo-replay) have **zero overlap** across all five OR-3 components; **Abbas et al. (2020) *Selective Dyna*** (`arXiv:2007.02418v3` / PMLR v119) partially overlaps `O3-DriftC` on selective planning down-weighting (Eq. 2 softmax weights over heteroscedastic variance, distinct from null-model normalization + hard zero shutoff) and **Moore & Atkeson (1993) *Prioritized Sweeping*** (40-pp. CMU RI author preprint; Springer journal PDF HTTP 503) partially overlaps `O3-SearchA` on surprise-prioritized scheduling (unbounded tabular $\mathbf{preds}(i)$ heap vs. bounded 16–32 slot zero-raw-replay latent heap), locking both as mandatory Rival Steelmen while `O3-DriftA`, `O3-DriftB`, and `O3-ModA` have zero overlap across the audited literature.
- **Hardened Candidate Mechanism Space (Incorporating the Exact $\ell_\infty$-Operator Norm Contraction Fix):**
  1. **`O3-DriftA` (Coordinate-Projected Active-Subspace Drift Odometer):** Maintain per-coordinate cumulative drift $D_j(t) = \sum_{\tau \le t} \|\Delta\theta_{\text{enc},j}(\tau)\|$ ($O(d)$) and measure query staleness strictly along $q$'s active subspace $\Delta D(q, t) = \sum_j |q_j| (D_j(t) - D_j(q))$ ($O(d)$ per backup), preserving valid queries in stationary subspaces while decaying stale coordinates without raw-experience replay.
  2. **`O3-DriftB` (Linear Co-Transport on Unit Replacement):** Algebraically project affected model rows/columns in $O(r \cdot d)$ upon G&T unit replacement with bias transfer.
  3. **`O3-ModA` ($\ell_\infty$-Contractive Linear Low-Rank Residual Expectation Model):** $\hat{z}' = (1 - g_o) \odot z + g_o \odot (U_o (V_o^\top z) + b_o)$ with $g_o \in [0, 1]^d$ and $\max_{1 \le i \le d} \sum_{k=1}^{r} \lvert U_{o,ik} \rvert \, \|V_{o,\cdot k}\|_1 \le 1$. *(Why the $\ell_\infty$ bound is essential: coordinate-wise $g_o \in [0, 1]^d$ with only $\|U_o V_o^\top\|_2 \le 1$ is NOT $\ell_2$ non-expansive — counterexample $g_o=(0,1)^\top$, $U_o V_o^\top=[[0,1],[1,0]]$ yields $\|M\|_2 = \sqrt{2} > 1$. Bounding the $\ell_\infty$-operator max row-$\ell_1$ norm in $O(r \cdot d)$ work strictly guarantees $\|M\|_\infty \le 1$ for every coordinate-wise $g_o \in [0, 1]^d$, preserves linear expectation-model Bellman linearity (`PAR-13`), and maps directly onto Acorn's `LatentScalar` $\in [-1, 1]$ $\ell_\infty$ box; alternatively restrict $g_o \in [0, 1]$ to a scalar if $\ell_2$ contraction is desired.)*
  4. **`O3-DriftC` + `O3-SearchA`:** Normalized model-error throttling `α_plan(o) = α_base · max(0, 1 - e_mod(o)/e_null(o))` + bounded (`16–32` slot) latent TD-surprise query heap (zero raw observations/rewards), benchmarked head-to-head against Selective Dyna and Prioritized Sweeping.
- **Dev Falsifiers & Band-1 Proof Path:** `D-O3.1` (half-subspace rotation vs. stationary half), `D-O3.2` (reward-shift vs. doorway-shift vs. compute-matched `Sarsa(λ)`). Prove **`C2` naive-Dyna Bellman-bias obstruction FIRST**, then `StrictOnceOnlyNoReplay`, $O(r \cdot d \cdot \text{planBudget})$ `CostedWith`, exact `Binary32` $\ell_\infty$-contraction of `O3-ModA`, `C3` separation, and formal `U6` proofs.

### Playbook C: OR-5 (`#170`) — Non-Inverted, Forgetting-Aware Continual Exploration Without Resets

- **Prior-Art Steelman Ladder (Acorn `PAR` baselines plus Playbook C external papers `Read-Verified` in [`literature-ledger.md`](literature-ledger.md)):** Acorn's **`PAR-10`** (`Controller.exploreRate` `[Verified]`), **Tokic (2010) VDBE** (Eqs. 6–7 EMA of TD-error magnitude, blind to silent improvement of unchosen arms), **Geist & Pietquin (2010) KTD** (JAIR 39:483–532 = `arXiv:1406.3270v1`, $O(p^2)$ RLS covariance & purely explorative Eq. 146), **`εz`-greedy (`PAR-8`)**, **Lee et al. (2024) UTE (`arXiv:2402.05439v1`)** (open-loop replay-bootstrapped ensemble std $\hat{\sigma} \to 0$ on extension length $j$ only), **Garivier & Moulines (2008/2011) Discounted UCB (`arXiv:0805.3415v1`)** (tabular $N_t(\gamma,i)$ + Thm. 13/Rem. 16 finite-horizon bandit separation against UCB-1), **Russac et al. (2019/2020) Weighted LinUCB (`arXiv:1909.09146v2`)** (D-LinUCB Alg. 1 & Lemma 4), and **Nonaka et al. (2025) *Efficient Restarts* (`arXiv:2510.11933v1`, ARLET @ NeurIPS 2025)** (tabular episodic partial/adaptive/selective restarts requiring known $H, T, \Delta_r, \Delta_p$).
- **Corrected Non-Inverted Mechanism Space (Reconciled After Primary-Source Audit):**
  1. **`O5-InvFresh` — Honestly Downgraded to `Prior-Art Adaptation` (Never Claimed as Standalone Structural Novelty):** Maintain exponentially decaying per-action visit trace $f'_{a,i} = \gamma_f f_{a,i} + \mathbb{I}[a_t = a]\, \phi_i(z)^2$ ($\gamma_f \in (0, 1)$, zero resets; reset slot to `0` on G&T replacement) and compute the Q-unit-matched uncertainty bonus $u_{\text{inv}}(z, a) = \sqrt{\sum_i \phi_i(z)^2 / (\epsilon_0 + f_{a,i})}$. Full-text inspection of **Russac et al. (`arXiv:1909.09146v2`, §1.1, Alg. 1, Lemma 4)** and **Garivier & Moulines (`arXiv:0805.3415v1`)** establishes that `O5-InvFresh` is the $O(d \cdot A)$ diagonal, single-trace specialization of `D-LinUCB` (under disjoint Kronecker action-context blocks with non-decaying floor $\lambda = \epsilon_0$) and tabular `D-UCB`, adapted to continual RL with G&T slot resets and Q-unit scaling. *(Still strictly sign-correct — taking failing action $a_1$ increases $f_{a_1,i}$ and decreases $u_{\text{inv}}(z, a_1)$, steering exploration onto stale/unchosen actions $a_2$ — and serves as the honest prior-art building block inside Playbook C, shifting to lazy timestamp decay or action-factorized freshness for Playbook E's $A = 4,104$.)*
  2. **`O5-StateSurge + O5-TempB` Coupled With `O5-InvFresh` (`[Proposed — Scoped Discovery Hypothesis Audited Against Read-Verified PC Sources; PC-06b Generic NeurIPS 2025–2026 Partial-Restart Scope Unread]`):** State-level TD-variance (`tdExcS2`, benchmarked against Tokic 2010 VDBE) or OR-3 model residual gates *when* to commit; `O5-InvFresh` selects *which* unchosen/stale action or option to pursue; and **online mid-option interruption** aborts stale commitments on reward surprise or fresh-state arrival — strictly beyond open-loop `UTE` (`Algorithm 1` lines 9–12), myopic `VDBE`/`KTD`/`D-LinUCB`, and tabular episodic restarts (`arXiv:2510.11933v1`).
- **Dev Falsifiers & Band-1 Proof:** `D-O5.1` (reset-free shifting deep chains $L \in \{8, 16, 24\}$ testing `t = 500k` re-arming and $a_1 \to a_2$ trap immunity), `D-O5.2` (vs. `v2.3`, `PAR-10`, VDBE, UTE, Discounted UCB / D-LinUCB), `D-O5.3` (B4-hard capacity-forced forgetting). Band-1 proves temporal uniformity, `StrictOnceOnlyNoReplay`, and an infinite-horizon continuing-MDP `Fork F4` `AllBut δ` re-arming theorem separating fixed $\gamma_f < 1$ under G&T representation churn and silent-improvement regimes from static $1/\sqrt{N}$ UCB and reward-drop triggers (explicitly extending beyond Garivier & Moulines `arXiv:0805.3415v1` Thm. 13 / Rem. 16's finite-horizon bandit separation). *(Any unnamed NeurIPS 2025–2026 partial-restart exploration paper beyond `arXiv:2510.11933v1` stays flagged `Unread` in §9.1 until pinned.)*

### Playbook D: M2 Capacity Rung (`#276` / `#464`) — Staged Contract Closure & Realistic Executing-Learner `ModeBMission`

- **Four Verified Code-Level Obstructions Confronted Explicitly `[Verified]`:** (1) `R2A2CapCore.lean:83,87,170` sets `defaultBetaMin = -16.0` ($\alpha_{\min} \approx 1.125 \times 10^{-7} < \operatorname{ulp}(4.0)/2 \approx 2.38 \times 10^{-7}$), making `Binary32` weight absorption reachable; (2) `applyRewNorm` leaves `sigmaR` unchanged on $r = 0$ and unbounded without world reward-scale bounds; (3) full `v2.3` couples 64 G&T + 16 recurrent units + proposer; (4) `FreezesOnTrial` / `NeverFinished` still lacks `DeclaredPartition` wiring (Obligation 25) and `tenDoorCapacityArch` is a closed 6-constructor enum.
- **Staged Execution (`D1 -> Spike A -> D2`):**
  - **D1 (Contract & Open-Quantifier Closure):** Wire `DeclaredPartition` / `FreezesWithWindowAt` into `FreezesOnTrial` & `NeverFinished` (Obligation 25); replace closed `tenDoorCapacityArch` with open `MemoryWithin` + `PolyWork.QueryWorkAgent` (Obligations 19 & 26); build unified `SituatedCapacityCampaign` joining Condition `(e)` + `SmallShare 10` (`6.25% <= 10%`) + `BeyondCapacity` (Obligations 17 & 32).
  - **Stage-0 Spike A (Mandatory Mathematical Feasibility Gate):** Off-repo `bv_decide` + exact-rational interval probes verifying whether bounded binary-reward $\{0, 1\}$ campaign trajectories stay strictly above `Binary32` absorption or require an explicit Obligation-5 restricted-capacity executing learner configuration (e.g., linear `Swift-Sarsa` / `bankSize = 0` `R2A2Cap` with justified `betaMin` / weight-scale rail).
  - **D2 (Executing-Learner `ModeBMission` — 4 Modular Inductive Lemmas, Zero Unrolling):** Over the Spike-A-cleared Obligation-5 restricted-capacity configuration: **L1** (`TrajPlasticInv` preserved along admitted binary-reward trajectories: weights in $[-W_c, W_c]$, `sigmaR ∈ [σ_lo, σ_hi]`, $\alpha \ge \alpha_{\text{active}} > 2 \cdot \operatorname{ulp}(W_c) / (\delta_{\min} \cdot \phi_{\min})$); **L2** (far-from-optimal tracking regime $|\delta| \ge \delta_{\min} \wedge |\phi_i| \ge \phi_{\min} \implies |dw| \ge 2 \cdot \operatorname{ulp}(w)$ -> Lyapunov drift within $\le K_{\text{relearn}}$ steps under `AllBut δ_slot`); **L3** (calm retention with $\le L$ lapses); **L4** (symbolic $N$-slot induction discharging `ModeBMission`). All leaf goals stay **typed `have` subgoals inside real `module` files** (zero wrapper stripping).

### Playbook E: Band-3 Readiness (`#71` ARC-AGI-3, `#236` Microduck) — Strictly Isolated

- **Physical Band-3 Air-Gap:** Sealed Band-3 assets stay unmounted, boundary-hook denied, and POSIX-ERE Seatbelt-blocked (canary-verified) across Stages 0–2; zero contact without explicit Human Owner authorization ([`INTENT.md`](../../INTENT.md)).
- **Public-Spec Band-2/Band-1 Prerequisites:**
  - *ARC-AGI-3 (`#71`):* `AcornAgentV2/Config.lean:42` caps `maxAgentActions = 4096` (insufficient for `4,096` `ACTION6(x,y)` + `7` discrete actions = `4,103`), and `Acorn.Wire` v1.0 transmits opaque `Fin maxActions` with zero `(x, y)` descriptors `[Verified]`. Preserve `U5` generality via either **Path E1** (Layer-0 `Acorn.Wire` v2 optional generic `SensorWord` action descriptors) or **Path E2** (`maxActions >= 4104` + pure experience-learned low-rank action embeddings + lazy `O5-InvFresh` decay).
  - *Microduck (`#236`):* Combine Playbook A's 2-hit admission-filtered curation + non-aliased scalars with Acorn's already-implemented **`PAR-19` / `PAR-20`** real-time async semantics `[Verified]`, tested strictly on synthetic Band-2 continuous streams.
- **Explicit Non-Goal:** Acorn's parked internal M4 chain (`#329 -> #330/#269 -> #331 -> #332` offline RSI) remains completely separate inside `rbeauchamp/acorn` and outside `arda` scope.

---

## 6. Statistical Protocol, Anti-Gaming Defenses & Honest TCB

### 6.1 Three-Tier Phase-0 Statistical Protocol & Calibrated Gates

1. **Tier 1 — Dev Triage (`dev_eval`):** Fixed $N_{\text{dev}} \in [5, 8]$ seeds strictly on visible `dev` streams (**zero `O_novel` queries during search**; any Stage-2 continuous drift monitoring must use anytime-valid sequential inference such as Ville's inequality / mixture e-values or $\sum_g \alpha_g \le 0.01$, never repeated fixed-sample Šidák peeking).
2. **Tier 2 — Single-Shot Untouched Confirmatory Split (`confirmatory_eval`):** Fresh untouched disjoint $N = 20$ split enforcing Acorn Matrix A verbatim (`[Verified]`): $W \ge 15/20$, $\alpha_{\text{seed}} = 0.0005$ ($\alpha_{\text{study}} \le 0.01$), paired bootstrap 95% CI lower bound $> 0$; B3 beats per-seed `U_B3_rand(s) <= 653.60` (`∈ [633.16, 645.69]`), `E_stat`, and `const = 0.0` with `τ_half < 17,500`, `ρ_plast >= 0.70`; Suite A clears `I_v2 >= 1,200` and `I_v2 - I_rand >= 1,200`; B1/B2/B4 remain cleared.
3. **Tier 3 — 0-Bit One-Shot Blind Virgin `O_novel` (`o_novel_oneshot`):** Evaluated **once** at sprint freeze ($N = 20$, $W \ge 15/20$, Holm/Bonferroni-adjusted if $m > 1$ finalists) on a structurally distinct world selected blindly by an independent Referee.
4. **Anti-Class-C & Two-Part Parity Rules:**
   - **Admissible Effective-Quantity Grammar:** Class-B constants declare their physical quantity from `{Rate α, Horizon H_eff = 1/(1-λ), Capacity K, Count N, LinearThreshold θ}` (banning `log`/`logit`/`exp`/`sigmoid` compression); `[c/2, 2c]` varies the declared quantity via **joint $3^k$ sweeps** ($k \le 2$; axis + diagonal corners if $k > 2$), beating rebuilt `HEAD` `wire-agent` across the bracket.
   - **Two-Part `Binary32`/`f64` Parity:** (a) lockstep forced-action bounded scalar/Q discrepancy, AND (b) across-seed distributional non-degradation (respecting Acorn Cycle 3's proved `4.77%` single-tie-flip floor `[Verified]`).
   - **Band-2 vs. Band-1 `U6` Separation:** Automated Band-2 `hard-to-vary` empirical subtractive ablations catch inert Class-C padding; Band-1 `U6` formal necessity requires proving distinct mathematical impossibility counterexample theorems in Lean 4 (never `lake build` breakage).

### 6.2 Honest Trusted Computing Base (TCB)

Lean `v4.37.1` kernel, `leanchecker`, `Regula`, host C/C++ compiler (`-ffp-contract=off -fno-fast-math`), host OS kernel & Seatbelt (strictly for stateless `wire-agent`, live canary-checked), OS VM (`tart`) for untrusted third-party elaborators, SQLite WAL + `< 250` LOC 0%-logic `arda_sys_ffi.c`, same-UID process read isolation where clean-room referee tools run without VM boundaries (explicitly accepted residual TCB), correlated model priors across independent referees, irreducible steganographic replay inside declared `Float32` arrays (mitigated by `OnceOnlyNoReplay` + blind `O_novel` + paired code inspection), and Human Owner intent judgment.

---

## 7. Phased MVP-First Roadmap & Ex-Ante Kill / Pivot Gates

| Stage | Timeline & LOC Cap | Concrete Deliverables | Quantified Exit Criteria | Ex-Ante Kill / Pivot Gate |
| :--- | :--- | :--- | :--- | :--- |
| **Stage 0** *(Rival A0 — Planes 1 & 2, Zero Custom Code)* | **Weeks 1–2** (`0` LOC in `arda/`) | 1. Deploy Lean `v4.37.1` `grind?` + built-in `Lean.LibrarySuggestions.Default` (`SineQuaNon`/`MePo`, 0 LOC!) + `aesop?` + off-repo `bv_decide`/`plausible` on 3 `AcornVerif/` files. 2. Clear `9` remaining unread CRL PDFs + `6` classic RL baselines in full; wire OpenAlex MCP & compliant non-`curl\|sh` `lean-lsp-mcp` (fallback: `lake env lean`). 3. Rebuild `HEAD` `wire-agent`; run **Wave-1 OR-2 + OR-5** on isolated `0`-ULP GPU Phase-0 harness + `hard-to-vary` + 0-bit Referee `O_novel`. 4. **Spike A:** Playbook D `bv_decide`/interval probe (`defaultBetaMin=-16.0` & `sigmaR`). 5. **Spike B:** 1-day `llama-server` + `OProver-32B` spike on **stratified `N >= 50` post-`grind?` residual in-module `have` leaves** across `Binary32`, `Cslu`, `Capacity`, and `OnceOnly` families. | `grind?` + `Default.lean` cuts `>= 25%` manual proof boilerplate with `0` Regula errors; all `9` CRL PDFs + `6` classic baselines `Read-Verified` (or paywall-verified `Unread`); Wave-1 yields either a Matrix-A-cleared OR-2/OR-5 candidate (Tier-2 + Tier-3 0-bit `O_novel` + two-part parity + `hard-to-vary 5/5`) OR a formal Band-1 `C2` obstruction proof; Spikes A & B yield concrete go/no-go data. | **Kill local 32B proving immediately** if Spike B closes `< 15%` of stratified `N >= 50` residual leaves OR yields `< 25%` wall-clock/frontier-token ROI; **pivot Playbook D2** to linear/restricted `betaMin` config if Spike A confirms reachable `Binary32` absorption; **fallback to `lake env lean` / direct OpenAlex REST** on Day 1 if MCP setup stalls. |
| **Stage 1** *(Rival A+ — Minimal Pure `Init`/`Std` Spine)* | **Weeks 3–4** (`< 600–900` LOC pure `Init`/`Std` + `< 250` LOC C FFI) | 1. Author earned `ArdaCore` + `ArdaAcorn` in `rbeauchamp/arda` (`Regula`, `lean-intent`, `lean-no-comments`, `policy: forbid` with kernel-checked `*Refutations.lean`, **zero `.py`**, **zero `import Lean`** -> `< 5 MiB` binary). 2. Ship generic 3-table SQLite WAL (`runs`, `seeds`, `sources`), `arda-guard` boundary hook, fixed POSIX-ERE Seatbelt + live canary for `wire-agent` only, seed preloader, and clean-room paired **two-blind-referee** staging runner. 3. Run **Wave-2 OR-3 (`#15`)** + Band-1 formalization of Wave-1 winner & **Playbook D1** contract closure. 4. Execute **Rival A+ Split 1 + Split 2** (including 20-question blind owner comprehension quiz). | Passes `Regula`, `lean-intent`, and `lean-no-comments` (`0` warnings, `< 5 MiB` `arda-guard`); live Seatbelt canary exits `RC != 0` on Band-3; `*Refutations.lean` proves ledger/seed/source/2-referee invariants; Wave-1 Band-1 PR (or `C2` obstruction) & Playbook D1 PR pass target gate + paired blind referees; Split 1 + Split 2 data logged verbatim. | **Freeze Stage-1 code** if pure Lean exceeds `1,000` LOC before Wave-2 runs; **kill Stage-2 `WorldModel`/`WorkQueue` outright** if Stage 1 clears `>= 85%` owner comprehension AND `< 30%` mode-collapse / `< 25%` duplicate lemma work; **halt OR-3 Dyna wiring & publish `C2` obstruction** if OR-3 fails to beat compute-matched `Sarsa(λ)` on `D-O3.2` after 2 sprints. |
| **Stage 2** *(Plane 3 Earned Graduation Only)* | **Weeks 5–8** (Earned modules only) | 1. Only modules passing Spike B & Split Test: optional generic `ArdaCore` QD/WorldModel (`Trace` + `EvalUnit`, corpus-calibrated stripped-diff novelty cutoff) and/or separate unclaimed `ArdaLean` (`import Lean`, typed in-module `have` leaves, `<= 4` threads, Profile B2 `<= 76–78 GiB`). 2. Complete Playbook D2 M2 `ModeBMission` & Playbook E public-spec Band-2 prerequisites (`Acorn.Wire` v2 / `maxActions >= 4104`, `PAR-19/20`). | Verified peak RAM `<= 76–78 GiB` under Profile B2; Band-2 `ALL-SUITE-DIAGNOSTIC-CLEARED` + M2 `ModeBMission` + paired-referee Stage-1 Discovery (or honest `C2` obstruction) ready for explicit Human Owner **Permanent Two-Rule Human Floor** decision on first Band-3 Stage-2 run (`#71`/`#236`). | **Conditional `vllm-mlx` install** ONLY if Spike B passed AND profiling proves `llama-server` prefill bottlenecks; **zero Band-3 touch** without explicit Human Owner authorization. |

---

## 8. Independent Adversarial Red-Team & Blind Peer-Review Audit Summary

Two independent fresh-context reviewers audited the initial 8-module architecture draft strictly blind to each other, returning **`REJECT`** (`6` blocking, `4` major, `4` minor) and **`MAJOR_REVISION`** (`4` blocking, `5` major, `5` minor). Every single one of those **28 findings** was resolved in a delete-first rebuild and independently re-verified in Round 2 (**unanimous `ACCEPT_WITH_NOTES`**, **`28/28` Round-1 findings closed**, **`0` blocking or major regressions**), with all 9 Round-2 mathematical and engineering refinements folded directly into §§3–7 above.

| Major v1 Failure Caught by Blind Reviewers | Review Angle | Exact Hardening Applied |
| :--- | :--- | :--- |
| **Live-reproduced 100% silent Band-3 Seatbelt `(?i)` fail-open bypass** + build/compiler/GPU crashes | Adversarial Red-Team | Removed Seatbelt around build/gate toolchains (`tart` VM for untrusted code); fixed POSIX-ERE bracket regex (`[Mm][Ii]...`, optional `[-_]?`), `/dev/null`, canonical `/private/tmp`, zero `mach-lookup`, and mandatory live startup canary strictly for stateless `wire-agent` (**live-verified `RC=1` on all 4 synthetic Band-3 canaries**). |
| **Falsified `Lean.LibrarySuggestions` "empty" premise + `import Lean` ~180 MiB hook bloat** | Red-Team & Peer Review | Killed custom 300-LOC `.olean` BM25 indexer (Lean `v4.37.1` ships `Default.lean` `SineQuaNon`/`MePo` at **0 LOC**); enforced pure `Init`/`Std` `< 5 MiB` `ArdaCore` / `arda-guard` (zero `import Lean`; Stage-2 `ArdaLean` strictly separate unclaimed binary). |
| **Premature 8-module core (`~10k+` proof LOC) + `#332` RSI creep + target schema leakage** | Red-Team & Peer Review | Executed full Kill List; elevated zero-code off-repo GPU + `grind?` workflow to Stage 0; excluded `#332` RSI as an explicit Non-Goal; cleanly split 3 planes and generic 3-table SQLite DDL (`runs`, `seeds`, `sources`); gated Stage 2 on Rival A+ Split Test. |
| **Bypassable/suffocating `MechDSL` + AST constant-diff check + retired constant cap** | Adversarial Red-Team | Killed `MechDSL` and AST constant-count checks outright; replaced with native open-ended Lean 4 + admissible effective-quantity (`H_eff`) joint $3^k$ `[c/2, 2c]` plateaus + `hard-to-vary` empirical ablations + paired blind diff review. |
| **Iterative 1-bit `O_novel` leakage (shared DB, pre-leaked specs, multi-island streak resets) + zero multi-wave statistical control** | Red-Team & Peer Review | Killed iterative `O_novel` and HackProbe engine from search; adopted 3-tier statistical protocol (`N_dev`, untouched Matrix A `N=20` split, **0-bit one-shot Referee-chosen virgin `O_novel`**). |
| **1-referee downgrade, author anchoring summaries, test suites violating `policy: forbid`, and ungranted spend** | Adversarial Red-Team | Restored mandatory **paired two independent blind referees** on Discovery; banned author anchoring summaries; replaced test suites with kernel-checked `*Refutations.lean`; enforced explicit owner spending bounds. |
| **False Playbook D `L1–L2` (`defaultBetaMin=-16.0` `Binary32` absorption, unbounded `sigmaR`, full `v2.3` coupling, open `DeclaredPartition`)** | Scientific Peer Review | Split into D1 (contract/quantifier closure) -> Stage-0 Spike A (`bv_decide`/interval feasibility) -> D2 (Obligation-5 restricted-capacity trajectory-restricted `TrajPlasticInv` over $\{0, 1\}$ rewards, qualified to $\lvert\delta\rvert \ge \delta_{\min} \wedge \lvert\phi_i\rvert \ge \phi_{\min}$). |
| **Playbooks A–C mechanistic bugs (sign-inverted `O5-UncA`, wrong B3 blame, `MicroduckAdapter` timestamp thrashing, non-contractive `O3-ModA` $\ell_2$ norm counterexample)** | Scientific Peer Review | Replaced `O5-UncA` with Q-unit-scaled non-inverted `O5-InvFresh` audited vs. `PAR-10`/VDBE/KTD/UTE/Discounted LinUCB; fixed B3 blame; added 2-hit + TD-surprise admission gate in Track A2; upgraded `O3-DriftA` to $O(d)$ subspace drift and `O3-ModA` to $O(r \cdot d)$ $\ell_\infty$-contractive linear residual model; downgraded unread white-space claims cleanly. |
| **Workstation RAM omission (`lean-lsp-mcp` + Lean threads), wrapper-stripping vacuity, and `Acorn.Wire` `4,103 > 4,096` actions** | Red-Team & Peer Review | Rebuilt `128 GiB` budget (`<= 76–78 GiB` hard ceiling, `<= 4` threads, `flock` burst lease); banned wrapper stripping (in-module `have` leaves only); documented Paths E1/E2 & `PAR-19/20`; stratified `N >= 50` Spike B. |

---

## 9. Unresolved & `UNREAD` Register (Honest Gaps)

### 9.1 Primary-Source Literature Audit Status (Reconciled in [`literature-ledger.md`](literature-ledger.md))

- **Playbook B (OR-3 `U4`/`C1`) — `4/4` `Read-Verified`:** `arXiv:2507.09177v1` (*CRL by Planning with Online World Models*), `arXiv:2503.04256v4` (*DRAGO*), **Abbas et al. (2020) *Selective Dyna*** (`arXiv:2007.02418v3` & ICML 2020 PMLR v119), and **Moore & Atkeson (1993) *Prioritized Sweeping*** (40-page MIT AI Lab / CMU RI author preprint; SpringerLink journal PDF `10.1007/BF00993104` returned HTTP 503 and stays uninspected). Full equations, SHA-256 provenance, and Rival Steelman verdicts live in [`literature-ledger.md`](literature-ledger.md).
- **Playbook C (OR-5 `U4`) — `6` `Read-Verified`, `1` Unlocated Scope Item `Unread`:** `arXiv:2402.05439v1` (*UTE*), **Tokic (2010) *VDBE*** (author archive PDF), **Geist & Pietquin (2010) *KTD*** (JAIR 39:483–532 = `arXiv:1406.3270v1`), **Garivier & Moulines (2008/2011) *Discounted UCB*** (`arXiv:0805.3415v1` & HAL `hal-00281392`; Springer ALT 2011 proceedings PDF paywalled and unbypassed), **Russac et al. (2019/2020) *Weighted LinUCB*** (`arXiv:1909.09146v2` — triggering the honest downgrade of standalone `O5-InvFresh` to **Prior-Art Adaptation**), and **Nonaka et al. (2025) *Efficient Restarts in Non-Stationary Model-Free RL*** (`arXiv:2510.11933v1`, ARLET @ NeurIPS 2025). *(Acorn's own `PAR-10` is `[Verified]`.)* **Remaining `Unread` scope note:** no additional NeurIPS 2025–2026 main-track partial-restart exploration paper was located beyond `arXiv:2510.11933v1`; any unnamed paper intended by the prior generic mention remains honestly `Unread` until pinned.
- **Playbook A (OR-2 `U4`) — `5` `Read-Verified`, `1` `Abstract-Only`:** `arXiv:2302.03281v2` (*UPGD*), `arXiv:2607.24996v1` (*Calibrated Partial Resets*, distinct same-author Jul 2026 open-access paper), `arXiv:2603.00903v1` (*Principled Fast & Meta Knowledge Learners* / FAME), `arXiv:2504.08161v3` (*Rethinking the Foundations for CRL*), and `arXiv:2610.41809v2` (*CRL Is an Integration Problem*) are `Read-Verified`. **Remaining `Abstract-Only` source:** ICLR 2026 submission `OpenReview: UJqXhFFzKu` (*Continuous Continual Backpropagation*, CCBP) returned HTTP 403 (`ChallengeRequiredError` anti-bot gate, not bypassed) and stays honestly `Abstract-Only` in [`literature-ledger.md`](literature-ledger.md).
- **Low Priority / Non-Blocking (`UNREAD` or `PARTIAL`):** `arXiv:2502.18864v2` (Google AI Co-Scientist full 5.88 MB PDF; verified via arXiv abstract, Google Research blog, and Google Cloud documentation); Epoch AI companion spreadsheet; `arXiv:2605.04677` and `arXiv:2612.02290`; DGM Appendix H concluding diff; full effect-size tables of `arXiv:2508.06709`, `2506.02592`, `2604.22891`, and `2611.18616v1`; `BFS-Prover-V2` / `Leanabell-Prover-V2` Putnam tables and `Leanabell` SPDX; and `LeanHammer` / `lean-smt` / `Pantograph` Lean `v4.37.1` compatibility builds.

### 9.2 Open Empirical Assumptions

1. **Pure-math-to-software proof transfer (`[Assumption]`):** Whether Anthropic's formal-math $\lambda = 0.89$ parallel scaling and `OProver-32B`'s `93.3%` miniF2F Pass@32 transfer to tightly coupled `Binary32` software proofs, plus local `llama-server` throughput and 4-bit vs. 8-bit proof accuracy — **settled by Stage-0 Spike B** (`N >= 50` stratified post-`grind?` residual leaves).
2. **`Binary32` absorption & `sigmaR` bounds on M2 targets (`[Assumption]`):** Reachability on restricted-capacity executing configurations — **settled by Stage-0 Spike A**.
3. **MCP runtime checks (`[Assumption]`):** `lean-lsp-mcp` live behavior on Lean `v4.37.1` `module` files and OpenAlex MCP headless OAuth 2.1 persistence — **settled on Stage-0 Day 1** (with zero-dependency `lake env lean` and direct OpenAlex REST fallbacks).
