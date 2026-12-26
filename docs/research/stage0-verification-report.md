# Stage-0 Verification Report: OpenAlex Live Queries, Lean `v4.37.1` Proof-Automation Trial, and Playbook D Spike A

> **Top-Line Summary:** All three Stage-0 zero-install technical checks were executed live on December 26, 2026 against OpenAlex and an isolated, read-only detached copy of [`rbeauchamp/acorn`](https://github.com/rbeauchamp/acorn) at commit `97feb23c8f8a41a3e16e69dab86ac8ddef5b468a` (`leanprover/lean4:v4.37.1`, zero target edits, zero Band-3 world contact). **Check 1** confirms direct OpenAlex REST (`https://api.openalex.org/works`) works immediately with zero authentication (`HTTP/2 200` in `0.27–0.78 s`), while `https://mcp.openalex.org/mcp` requires interactive browser OAuth 2.1 PKCE (`HTTP/2 401`), making direct REST the Stage-0 default. **Check 2** shows that blind whole-theorem `grind`/`aesop`/`grind +suggestions` closes only `2%–6%` of custom verification theorems, whereas interactive subgoal refactoring with `grind?` and targeted `Lean.LibrarySuggestions.Default` — stripped back to explicit `grind only [...]` — cuts theorem proof boilerplate by **`33.1%`** (`857 -> 573` lines across `80` theorems in `3` representative `AcornVerif/` files, clearing the `>= 25%` exit criterion) with **`0` Regula errors**, **`+1.3%` elaboration-time delta**, and `100%` exact `AxiomPins` compliance once one choice-free pinned theorem stays constructive. **Check 3 (Spike A)** confirms **NO-GO on unmodified `defaultBetaMin = -16.0`** (dynamically reachable `Binary32` weight absorption starting at step `10,431` on periodic `{0, 1}` rewards and locking `wBias` bit-for-bit for `5,000/5,000` regime-shift steps, projected `~5.94 × 10^5` steps to unfreeze) and **GO WITH PIVOT** for Playbook D2 onto an Obligation-5 restricted-capacity `{0, 1}` learner with `betaMin >= -10.0` (recommended `betaMin = -8.0`, yielding `0` Phase-2 and `0` initial post-shift tracking-regime absorbed steps with `firstMove = 0`, distinct from terminal `Q*` fixed-point rounding, and exact 2-state `sigmaR ∈ {0, 1}` closure), while reconciling Playbook D with `rbeauchamp/acorn` PRs `#672`, `#674`, and `#675`.

*This report records primary verification evidence beneath `arda`'s stable public contract in [`INTENT.md`](../../INTENT.md) and [`docs/concepts/domain-model.md`](../concepts/domain-model.md), settling the Stage-0 operational checks and open empirical assumptions registered in [`autonomous-rd-landscape-and-architecture.md`](autonomous-rd-landscape-and-architecture.md).*

---

## Plain-English Overview

Before spending weeks building custom helper software or attempting a complex mathematical proof, good science checks its riskiest technical assumptions cheaply and honestly. Our Stage-0 research blueprint ([`autonomous-rd-landscape-and-architecture.md`](autonomous-rd-landscape-and-architecture.md)) rested on three unverified practical bets: whether OpenAlex literature tools work cleanly out of the box, whether Lean `v4.37.1`'s built-in proof automation genuinely cuts manual proof writing on real target-project files without hurting soundness checks, and whether tiny floating-point rounding effects can silently freeze a continual learner's weights and derail Playbook D's capacity-rung proofs.

We tested all three bets live without installing any global packages, downloading model weights, modifying `rbeauchamp/acorn`, or touching sealed Band-3 worlds (`#71` ARC-AGI-3 and `#236` Microduck). Every test produced a clear, actionable answer — including two subtle failure modes that would have cost significant wasted effort if left unchecked:

1. **Literature search works immediately via OpenAlex REST, not headless MCP:** The official OpenAlex MCP endpoint rejects unauthenticated or headless requests (`HTTP 401`) because it supports only interactive browser OAuth 2.1 login, whereas OpenAlex's standard REST API returns rich citation, abstract, and open-access PDF links in under a second with zero setup. Live inspection also caught an OpenAlex author-disambiguation error on a key continual-RL paper (`W3035020106`), reinforcing why metadata indexes are search aids only and never replace direct full-PDF inspection.
2. **Lean `v4.37.1`'s `grind?` cuts real proof boilerplate by a third when used interactively, not blindly:** Asking `grind`, `aesop`, or `grind +suggestions` to prove whole custom theorems from scratch without hints fails on `94%–98%` of theorems, and firing built-in library suggestions across an entire Mathlib-importing file is slow (`21.6×` slower than bare `grind`). Used interactively on proof subgoals and stripped back to explicit `grind only [...]` calls, however, `grind?` cut theorem proof lines by **`33.1%`** across three diverse `AcornVerif/` files (`3.83 s -> 3.88 s` compile time) and passed `rbeauchamp/acorn`'s full Regula `v0.20.1` kernel-replay audit (`372` modules, `32,121` constants, `0` errors) — while surfacing one subtle caveat that `grind` can introduce `Classical.choice` into theorems explicitly pinned as choice-free.
3. **Playbook D2 must pivot away from unmodified `defaultBetaMin = -16.0`:** Both bit-level formal proofs and live execution of `rbeauchamp/acorn`'s real `R2A2Cap` learner show that `defaultBetaMin = -16.0` allows ordinary alternating `{0, 1}` binary rewards to push the step size down until floating-point rounding completely swallows every weight update. Worse, once that happens alongside an opposing eligibility-like trace `hBias`, shifting permanently to constant `r = 1.0` leaves the weight completely frozen bit-for-bit across `5,000` consecutive steps (roughly `594,000` steps to unfreeze). By contrast, reward normalization (`sigmaR`) is completely safe and stays strictly inside `{0, 1}` on binary rewards, and raising the step-size floor to `betaMin = -8.0` (or `-10.0`) eliminates every Phase-2 and tracking-regime absorbed step (`firstMove = 0`, converging cleanly to `Q*`, with only expected terminal fixed-point rounding once converged). Finally, inspecting `rbeauchamp/acorn`'s latest commit (`97feb23c`) shows that two major open-quantifier prerequisites listed in our earlier Playbook D draft (`#674` open mutable-memory capacity separation and `#672`/`#675` open query/circuit work separation) have already landed upstream.

---

## Epistemic Status & Verification Environment

Every claim in this report carries an explicit epistemic tag aligned with [`INTENT.md`](../../INTENT.md):

- **`[Machine-Checked]`**: Verified directly by Lean `v4.37.1`'s kernel (`decide`, standard proofs, `lake build --wfail`, Regula `v0.20.1` kernel replay) or by Lean `v4.37.1`'s SAT-backed `bv_decide` strictly inside disposable off-repository scratch files (never committed to `rbeauchamp/acorn` or `arda`).
- **`[Observed]`**: Measured directly from live HTTP responses, timed Lean compilation runs, exact line counts, or executed `Acorn.R2A2Cap` trajectories on December 26, 2026.
- **`[Formally Argued]`**: Derived analytically from `[Machine-Checked]` and `[Observed]` quantities (for example, unfreezing-step projections from observed per-step `hBias` increments).
- **`[Unresolved]`**: Not yet established empirically or formally (for example, Stage-0 Spike B local 32B proving ROI and `lean-lsp-mcp` live behavior, which remain outside this zero-install verification pass).

| Parameter | Verified Value `[Observed]` |
| :--- | :--- |
| **Execution date (UTC)** | `2026-12-26` |
| **Pinned target repository & commit SHA** | `rbeauchamp/acorn` @ `97feb23c8f8a41a3e16e69dab86ac8ddef5b468a` (`#675`, immediately following `#674` @ `439d15989f5309663095f4f2be8d990f8e9a34d8` and `#672` @ `acfcad53ee46b80e16c2d10c23a6dbe502e13513`) |
| **Lean toolchain** | `leanprover/lean4:v4.37.1` (Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`, Release) |
| **Regula proof auditor** | Regula `v0.20.1` (`lake lint`, `standard-logical` profile) |
| **Isolation & custody posture** | Disposable detached scratch clone (`0` git remotes, `0` edits to target checkout, `0` Band-3 world files touched, `0` global package installs, full scratch directory deleted cleanly after verification) |

---

## Check 1 — OpenAlex Live Query & MCP Reachability Verification

### 1.1 Exact Reproducible Commands

All probes were read-only `curl` requests executed against the live OpenAlex REST and MCP endpoints with zero API keys and zero installed client libraries:

```sh
# 1. OpenAlex REST full-text / metadata search (continual RL + Selective Dyna)
curl -sS -D rest1_headers.txt -o rest1_body.json \
  -w "HTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s TIME_CONNECT=%{time_connect}s TIME_STARTTRANSFER=%{time_starttransfer}s SIZE=%{size_download}\n" \
  "https://api.openalex.org/works?search=Selective+Dyna+continual+reinforcement+learning&per-page=5"

# 2. OpenAlex REST title filter search (Selective Dyna)
curl -sS -D rest2_headers.txt -o rest2_body.json \
  -w "HTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s TIME_CONNECT=%{time_connect}s TIME_STARTTRANSFER=%{time_starttransfer}s SIZE=%{size_download}\n" \
  "https://api.openalex.org/works?filter=title.search:Selective+Dyna&per-page=5"

# 3. OpenAlex REST single-work lookup by canonical OpenAlex ID
curl -sS -D rest3_headers.txt -o rest3_body.json \
  -w "HTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s SIZE=%{size_download}\n" \
  "https://api.openalex.org/works/W3035020106?select=id,doi,title,publication_year,authorships,open_access,primary_location,referenced_works_count,cited_by_count"

# 4. OpenAlex MCP endpoint reachability (GET + JSON-RPC 2.0 POST initialize)
curl -sS -D mcp_get_headers.txt -o mcp_get_body.txt \
  -w "HTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s TIME_CONNECT=%{time_connect}s TIME_STARTTRANSFER=%{time_starttransfer}s SIZE=%{size_download}\n" \
  "https://mcp.openalex.org/mcp"

curl -sS -X POST -H "Content-Type: application/json" -H "Accept: application/json, text/event-stream" \
  -d '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26","capabilities":{},"clientInfo":{"name":"stage0-probe","version":"0.1"}}}' \
  -D mcp_post_headers.txt -o mcp_post_body.txt \
  -w "HTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s TIME_CONNECT=%{time_connect}s TIME_STARTTRANSFER=%{time_starttransfer}s SIZE=%{size_download}\n" \
  "https://mcp.openalex.org/mcp"

# 5. OAuth 2.1 discovery endpoints advertised by WWW-Authenticate
curl -sS -w "\nHTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s\n" \
  "https://mcp.openalex.org/.well-known/oauth-protected-resource/mcp"
curl -sS -w "\nHTTP_CODE=%{http_code} TIME_TOTAL=%{time_total}s\n" \
  "https://mcp.openalex.org/.well-known/oauth-authorization-server"
```

### 1.2 Raw Observed Endpoint Behavior `[Observed]`

| Probe | Method & Endpoint | HTTP Status | Total Latency (Connect / TTFB) | Payload Size | Rate-Limit / Auth Headers Observed |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **REST 1 (Search)** | `GET /works?search=Selective+Dyna+continual+reinforcement+learning&per-page=5` | `HTTP/2 200` | `0.780 s` (`0.050 s` / `0.545 s`; `db_response_time_ms: 83`) | `120,563 B` | `x-ratelimit-limit: 1000` (`$0.10`/day shared IP), `x-ratelimit-credits-used: 10` (`$0.001`), `x-ratelimit-remaining: 990` (`$0.099`) |
| **REST 2 (Title Filter)** | `GET /works?filter=title.search:Selective+Dyna&per-page=5` | `HTTP/2 200` | `0.694 s` (`0.033 s` / `0.529 s`; `db_response_time_ms: 21`) | `82,422 B` | `x-ratelimit-credits-used: 10` (`$0.001`), `x-ratelimit-remaining: 980` (`$0.098`), `x-ratelimit-reset: 19038` |
| **REST 3 (ID Lookup)** | `GET /works/W3035020106?select=...` | `HTTP/2 200` | `0.270 s` | `3,749 B` | **`x-ratelimit-credits-used: 0` (`$0`)**, `x-ratelimit-remaining: 980` (unchanged) |
| **MCP 1 (GET)** | `GET https://mcp.openalex.org/mcp` | **`HTTP/2 401`** | `0.233 s` (`0.066 s` / `0.233 s`) | `0 B` | `www-authenticate: Bearer realm="OAuth", resource_metadata="https://mcp.openalex.org/.well-known/oauth-protected-resource/mcp", scope="openalex:query"` |
| **MCP 2 (JSON-RPC POST)** | `POST https://mcp.openalex.org/mcp` (`initialize`) | **`HTTP/2 401`** | `0.096 s` (`0.028 s` / `0.096 s`) | `0 B` | Identical `Bearer realm="OAuth"` challenge; zero unauthenticated MCP session bootstrap |
| **MCP OAuth PR Meta** | `GET /.well-known/oauth-protected-resource/mcp` | `HTTP/2 200` | `0.100 s` | `204 B` | `authorization_servers: ["https://mcp.openalex.org"]`, `scopes_supported: ["openalex:query"]`, `bearer_methods_supported: ["header"]` |
| **MCP OAuth AS Meta** | `GET /.well-known/oauth-authorization-server` | `HTTP/2 200` | `0.101 s` | `519 B` | `grant_types_supported: ["authorization_code", "refresh_token"]`, `response_types_supported: ["code"]`, `code_challenge_methods_supported: ["S256"]` (no `client_credentials`) |

### 1.3 Observed Payload Fields & Metadata-Integrity Finding `[Observed]`

1. **Returned schema richness:** Each REST `/works` search returns top-level keys `['meta', 'results', 'group_by']` with **`64`** structured fields per work, including `id`, `doi`, `ids`, `title`, `display_name`, `publication_year`, `publication_date`, `authorships`, `open_access` (`is_oa`, `oa_url`), `primary_location` (`pdf_url`), `best_oa_location`, `locations`, `abstract_inverted_index`, `referenced_works`, `referenced_works_count`, `cited_by_count`, `cited_by_api_url`, `topics`, `has_fulltext`, `is_retracted`, and `updated_date`.
2. **Continual-RL retrieval quality:**
   - **REST 1** returned `248` total works (`5` on page 1), immediately surfacing directly relevant continual-RL planning papers: `W3117215073` (Khetarpal et al. 2022, JAIR, `611` citations, OA PDF), `W4310510766` (Kessler et al. 2023, PMLR v232, `34` citations, OA PDF), `W7225125980` (`arXiv:2610.41809`, Meinert et al. 2026, OA PDF), and `W4414691537` (`arXiv:2507.09177`, Liu et al. 2025, PMLR v267, `24` citations, OA PDF).
   - **REST 2** returned `4` total works, surfacing both the PMLR ICML 2020 entry `W3035020106` (`36` citations, `http://proceedings.mlr.press/v119/abbas20a/abbas20a.pdf`) and the arXiv entry `W3040472139` (`10.48550/arxiv.2007.02418`, `11` citations, `https://arxiv.org/pdf/2007.02418`) for *Selective Dyna-style Planning Under Limited Model Capacity*.
3. **Live metadata-disambiguation error caught:** On `W3035020106` (the PMLR proceedings entry for *Selective Dyna-style Planning Under Limited Model Capacity*), OpenAlex mis-attributes the first author as `"Muhammad Zaigham Zaheer"` (ORCID `0000-0001-8272-1351`) instead of `"Zaheer Abbas"`, whereas `W3040472139` (the arXiv record for the exact same paper) correctly lists `"Zaheer Abbas"`. This empirically validates `arda`'s monotonic reading invariant: OpenAlex metadata is strictly a bibliographic discovery index and must never be trusted for author attribution or technical claims without direct revision-pinned PDF inspection (`Read-Verified`).

### 1.4 Operational Decision & Fallback Guidance

- **Adopt direct OpenAlex REST (`https://api.openalex.org/works`) as the Stage-0 default `[Observed]`:** Zero client install, zero OAuth flow, sub-second latency, `0`-credit single-work ID lookups (`/works/<id>?select=...`), and `100` anonymous search/filter queries per day per shared IP (`10` credits per search out of `1,000` credits / `$0.10` daily IP budget). For heavier campaigns exceeding `100` searches/day, supply a free personal API key (`api_key=...`, raising the daily budget `10×` to `$1.00`/day = `10,000` credits/day per `meta.notice`).
- **Keep `https://mcp.openalex.org/mcp` strictly optional for interactive browser-backed sessions:** Because its authorization server advertises only `authorization_code` + `refresh_token` with PKCE `S256` (zero `client_credentials` or static bearer key), unattended or headless Stage-0 research loops should bypass MCP and query `https://api.openalex.org/works` directly.

---

## Check 2 — Lean `v4.37.1` `grind?`, `aesop?`, and `Lean.LibrarySuggestions.Default` Trial

### 2.1 Methodology & File Selection

Inside an isolated, detached read-only scratch clone of `rbeauchamp/acorn` (`97feb23c8f8a41a3e16e69dab86ac8ddef5b468a`, `0` remotes, lockfiles verified identical before copy-on-write seeding of `.lake`), we selected `3` representative Lean `v4.37.1` `module` files from `AcornVerif/` spanning three distinct proof families (zero Band-3 imports or files):

1. **`AcornVerif/CurrentIntervals.lean`** (`208` total lines, `9` theorems, `161` theorem proof lines): IEEE-754 `Binary64` / `UnpackedFloat` rounding and rational interval arithmetic (`linarith`, `omega`, `norm_num`, `ring`, `abs_le`).
2. **`AcornVerif/V2/AgentV2CapacityMemory.lean`** (`401` total lines, `24` theorems, `121` theorem proof lines): V2 capacity/memory bit-width embeddings (`byteListCode`, `v2StateBits`) and `SlotCodeSpec` concealment, covering, feasibility, and distinctness proofs (`omega`, `decide`, `Finset`).
3. **`AcornVerif/R2A2CapOnceOnly.lean`** (`1,083` total lines, `47` theorems, `575` theorem proof lines): `OnceOnlyNoReplay` / `OneStream` algebraic inductive case splits, array index invariants, `StateEquiv` symmetries, and executing `r2a2CapWireFactory` non-replay and non-freezing proofs.

To separate hype from real engineering impact, we ran **two distinct experiments**:

- **Experiment A (Blind Zero-Hint Whole-Theorem Replacement):** Replace every top-level `:= by` tactic theorem body (`50` tactic-mode theorems out of `80` total across the `3` files) with bare `grind`, `aesop` (scratch `import Aesop`), and `grind +suggestions` (scratch `import Lean.LibrarySuggestions.Default`, `maxHeartbeats 100000`), checking how many close completely without unfolding custom Acorn definitions or supplying structural induction/case splits.
- **Experiment B (Interactive Subgoal Refactoring + Stripping Back to `grind only [...]`):** Refactor the `3` files inside the disposable scratch clone using `grind?` and targeted `grind? +suggestions` (with `import Lean.LibrarySuggestions.Default` in `module` mode), then strip `import Lean.LibrarySuggestions.Default` completely back to explicit `grind only [...]` calls, compare head-to-head against `aesop` on the exact same refactored subgoal sites, and verify `lake build --wfail`, `#print axioms`, `AcornTools.AxiomPins.*`, and full **Regula `v0.20.1`** (`lake lint`, `standard-logical`).

```sh
# Exact verification commands executed inside the disposable scratch clone's lean/ directory
LAKE_ARTIFACT_CACHE=false lake env lean --version
LAKE_ARTIFACT_CACHE=false lake build --wfail AcornVerif.CurrentIntervals \
  AcornVerif.V2.AgentV2CapacityMemory AcornVerif.R2A2CapOnceOnly
LAKE_ARTIFACT_CACHE=false lake build --wfail \
  AcornTools.AxiomPins.CurrentNumerics AcornTools.AxiomPins.V2Primitives AcornTools.AxiomPins.Kernel
LAKE_ARTIFACT_CACHE=false lake build --wfail
LAKE_ARTIFACT_CACHE=false lake lint
```

### 2.2 Experiment A — Blind Zero-Hint Whole-Theorem Results `[Observed]`

| `AcornVerif/` File | Tactic `:= by` Thms (of Total) | Bare `grind` Closed (Time) | `aesop` Closed (Time) | `grind +suggestions` (`100k` hb) Closed (Time / Timeouts) |
| :--- | :---: | :---: | :---: | :---: |
| `AcornVerif/CurrentIntervals.lean` | `9` (`9`) | `0 / 9` (`1.68 s`) | `0 / 9` (`1.71 s`) | `0 / 9` (`25.97 s` / `0` timeouts; at default `200k` hb: `83.8 s`, `6/9` `isDefEq` timeouts) |
| `AcornVerif/V2/AgentV2CapacityMemory.lean` | `12` (`24`) | `0 / 12` (`2.15 s`) | `0 / 12` (`2.19 s`) | `0 / 12` (`64.99 s` / `1` timeout) |
| `AcornVerif/R2A2CapOnceOnly.lean` | `29` (`47`) | `1 / 29` (`1.82 s`) | `3 / 29` (`1.73 s`) | `2 / 29` (`30.82 s` / `2` timeouts) |
| **Aggregate (`3` files)** | **`50` (`80`)** | **`1 / 50` (`2.0%`, `5.65 s`)** | **`3 / 50` (`6.0%`, `5.63 s`)** | **`2 / 50` (`4.0%`, `121.78 s`, `21.6×` slower)** |

**Honest Interpretation of Experiment A `[Observed]`:** Blind one-shot replacement of whole custom theorems fails `94%–98%` of the time because Acorn's custom definitions (`UnpackedFloat.sub`, `byteListCode`, `v2StateBits`, `nonDirectOneStreamUpdates`, `StateEquiv`) are not `@[grind]`- or `@[aesop]`-annotated. Running `grind +suggestions` blindly across whole Mathlib-importing files also incurs a severe `21.6×` slowdown (`121.78 s` vs. `5.65 s`) and frequent `isDefEq` heartbeat timeouts (`6/9` on `CurrentIntervals.lean` at default `200,000` heartbeats). Note that `grind +suggestions` did close `satMaturity_val_beq_zero` (`7` manual lines) where bare `grind` failed, while `aesop` closed `3` trivial definitional/rewrite lemmas (`legalAct_eq_of_allowed`, `forwardBankCosted_eq_dummy`, `evalQValuesCosted_eq_dummy`).

### 2.3 Experiment B — Interactive Refactoring, `Lean.LibrarySuggestions.Default`, and Stripped Verification `[Observed]` & `[Machine-Checked]`

#### Built-in `Lean.LibrarySuggestions.Default` (`SineQuaNon`/`MePo`) in Lean `v4.37.1` `module` Mode

Using non-public `import Lean.LibrarySuggestions.Default` directly inside Lean `v4.37.1` `module` files works with zero custom code (`Lean.LibrarySuggestions.sineQuaNonSelector` is built-in) and successfully discovered unstated library lemmas on targeted subgoals in all three files `[Observed]`:

1. **`CurrentIntervals.binary64_add_unit_upper`:** `grind? +suggestions` automatically discovered `abs_le'` from Mathlib (collapsing the `by_contra`/`abs_le`/`linarith` tail to `grind only [abs_le']`; note it also emitted two unused `UInt64.toBitVec_*` suggestions that trimmed cleanly).
2. **`AgentV2CapacityMemory.SlotCodeSpec.smallShareConcealed.large`:** `grind? +suggestions` automatically discovered `Finset.card_fin` directly (`grind only [Finset.card_fin]`), strictly shorter than the original `rw [Finset.card_univ, Fintype.card_fin]; omega`.
3. **`R2A2CapOnceOnly.array_findIdx?_zero_none`:** `grind? +suggestions` automatically discovered `Array.findIdx?_eq_none_iff` and `Array.getElem_of_mem` from `Init`, collapsing the proof to `grind only [Array.findIdx?_eq_findSome?_zipIdx, Array.findIdx?_eq_none_iff, Array.getElem_of_mem, = Array.findSome?_eq_none_iff]`.
4. **Observed hygiene caveat:** On unsuccessful whole-theorem queries in `CurrentIntervals.lean`, `SineQuaNon` once surfaced an internal compiler-generated auxiliary proof name (`binary64_key_nonnegative_word._proof_1_7`), confirming that `+suggestions` output should always be reviewed and stripped to explicit public lemma lists before commit.

#### Measured Proof-Boilerplate Reduction & Compilation Timing (After Stripping `import Lean.LibrarySuggestions.Default`) `[Observed]`

| `AcornVerif/` File | Total File LOC (Before -> After) | All Theorem Proof LOC (Before -> After) | Refactored Theorems (Proof LOC) | Explicit `grind only` Calls | Elaboration Time (Orig -> Stripped) | Level-B `aesop` Closure on Same Sites |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `CurrentIntervals.lean` | `208 -> 158` (`-24.0%`) | **`161 -> 111` (`-31.1%`)** | `8 / 9` (`152 -> 102`, `-32.9%`) | `14` | `1.10 s -> 1.05 s` (`-4.5%`) | `0 / 14` (`0.0%`, `1.39 s`) |
| `V2/AgentV2CapacityMemory.lean` | `401 -> 353` (`-12.0%`) | **`121 -> 78` (`-35.5%`)** *(plus `-5` LOC in `def` proof fields)* | `14 / 24` (`102 -> 59`, `-42.2%`) | `22` | `1.29 s -> 1.36 s` (`+5.4%`) | `0 / 22` (`0.0%`, `1.63 s`) |
| `R2A2CapOnceOnly.lean` | `1,083 -> 875` (`-19.2%`) | **`575 -> 384` (`-33.2%`)** *(plus `-17` LOC in `def` proof fields)* | `27 / 47` (`411 -> 220`, `-46.5%`) | `31` *(`34 -> 31`; `3` choice-free `AxiomPins` reverts)* | `1.44 s -> 1.47 s` (`+2.1%`) | `1 / 34` (`2.9%`, `5.78 s`) |
| **Aggregate (`3` files, `80` theorems)** | **`1,692 -> 1,386` (`-306`, `-18.1%`)** | **`857 -> 573` (`-284`, `-33.1%`)** | **`49 / 80` (`665 -> 381`, `-42.7%`)** | **`67`** *(`70 -> 67`; `3` choice-free `AxiomPins` reverts)* | **`3.83 s -> 3.88 s` (`+1.3%`)** | **`1 / 70` (`1.4%`)** |

Representative high-yield reductions include `not_mem_learn_nonDirectOneStreamUpdates` (`29 -> 4` lines), `not_mem_reset_nonDirectOneStreamUpdates` (`26 -> 6` lines), `findGtVictim_lt` (`33 -> 17` lines), `model_mul_nonpositive` (`31 -> 16` lines), `r2a2CapMemoryPartition.sealed` (`14 -> 3` lines), `byteListCode_injective` (`16 -> 8` lines), `numerical64_above_one_gap` (`22 -> 12` lines), and `stateEquiv_symm` / `stateEquiv_trans` (`3 -> 1` and `5 -> 1` lines). Replacing the initial `70` `grind only` subgoals (`34` in `R2A2CapOnceOnly.lean`, before reverting `3` choice-free `AxiomPins` sites to reach the final `67` aggregate / `31` `R2A2CapOnceOnly.lean` calls) head-to-head with `aesop` closed only **`1 / 70` (`1.4%`)**, proving that `grind`'s cooperating arithmetic (`lia`/`linarith`), congruence closure, case splitting, and explicit definition unfolding — not backward rule search — drives the savings.

#### Soundness, Regula `v0.20.1`, and `AcornTools.AxiomPins` Audit `[Machine-Checked]`

1. **Full build under `--wfail`:** `lake build --wfail` completed cleanly (`5,715` jobs, `RC = 0`, zero warnings under `warningAsError := true` and Mathlib style linters).
2. **Full Regula `v0.20.1` kernel replay (`lake lint`, `standard-logical` profile):** Passed with **`0` Regula errors** (`RC = 0`, `25.63 s`, `regula: read 372 claimed modules and 32121 of their constants`, `regula: proof verdict: pass`). Every refactored theorem depended solely on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `sorryAx`, and zero custom axioms.
3. **Subtle choice-free `AxiomPins` caveat caught live:** When `grind only` was initially applied to `AcornVerif.R2A2CapOnceOnly.onArrival_iff_toOneStreamUpdate`, Regula `standard-logical` passed cleanly, **yet `lake build AcornTools.AxiomPins.Kernel` failed** because `AcornTools/AxiomPins/Kernel.lean:408` pins `onArrival_iff_toOneStreamUpdate` to the choice-free axiom set `#[propext, Quot.sound]`, whereas `grind`'s internal classical refutation introduced `Classical.choice`. (By contrast, sibling choice-free pinned theorem `noAgentReset_iff_toOneStreamUpdate` remained `[propext, Quot.sound]` even with `grind only`.) Keeping `toOneStreamDatum_arriving_iff` (`cases source <;> simp [toOneStreamDatum]`, `1` line, `0` axioms) and `onArrival_iff_toOneStreamUpdate` constructive restored **`RC = 0`** across all three axiom-pin modules (`AcornTools.AxiomPins.CurrentNumerics`, `AcornTools.AxiomPins.V2Primitives`, and `AcornTools.AxiomPins.Kernel`, `5,484` jobs) and Regula `lake lint` (`RC = 0`), while preserving the **`33.1%`** aggregate theorem proof-LOC reduction (`> 25%` Stage-0 exit threshold).

### 2.4 Operational Verdict for Check 2

- **PASS (`>= 25%` Stage-0 exit criterion cleared at `33.1%` with `0` Regula errors and `0` axiom-pin regressions):** Adopt Lean `v4.37.1` `grind?` + targeted interactive `Lean.LibrarySuggestions.Default` (`grind? +suggestions` on stuck subgoals only, never blind whole-file sweeps) immediately at `0` LOC. Always strip `import Lean.LibrarySuggestions.Default` back to explicit `grind only [...]` before commit, and check `#print axioms` / `AxiomPins` whenever touching choice-free pinned declarations.

---

## Check 3 — Playbook D Spike A (`Binary32` Absorption & `sigmaR`) and `rbeauchamp/acorn` HEAD Reconciliation

### 3.1 `rbeauchamp/acorn` HEAD Reconciliation (`97feb23c8f8a41a3e16e69dab86ac8ddef5b468a`) `[Observed]`

Inspecting `docs/mission-contract.md`, `docs/roadmap.md`, `packages/acorn-contracts-verif/AcornContractsVerif/{Capacity,PolyWork}.lean`, and `lean/AcornVerif/V2/AgentV2CapacityCampaign.lean` at `rbeauchamp/acorn` HEAD (`97feb23c`) reveals that two major D1 contract-closure gaps described in the earlier Playbook D blueprint have **already landed upstream**:

| Playbook D Item | Earlier Blueprint Status | Reconciled Status at `rbeauchamp/acorn` `97feb23c` `[Observed]` |
| :--- | :--- | :--- |
| **Open mutable-memory quantifiers replacing closed 6-constructor `tenDoorCapacityArch` (Obligations 19 & 26)** | Listed as open D1 work | **LANDED in `#674` (`439d1598`):** `packages/acorn-contracts-verif/AcornContractsVerif/Capacity.lean` defines `OpenStationaryBigCampaign`, `OpenBigScalingFamily`, and `closedEnum_stationaryBigCampaign_refutes_open` quantifying universally over all `MemoryWithin`-bounded `Kernel.Agent`s (zero `ParameterizedClass` restriction), while `lean/AcornVerif/V2/AgentV2CapacityCampaign.lean` instantiates them on `tenDoor` (`tenDoor_openStationaryBigCampaign`, `tenDoor_v2Bits_openStationaryBigCampaign`, `tenDoor_open_gap_and_neverFinished`, `tenDoor_open_capacityDependent`) and `codeDoors` (`codeDoors_openBigScalingFamily`) alongside `allAssignments_closedEnum_gap_refutes_open`. |
| **Open per-step work separation (`PolyWork` `(d4)`, Obligation 20)** | Listed as open D1 work (`QueryWorkAgent`) | **LANDED in `#672` (`acfcad53`) & `#675` (`97feb23c`):** `AcornContractsVerif.PolyWork` lands both `QueryWorkAgent` AND stronger `CircuitWorkAgent`/`circuitWorkClass` (charging constants, atomic obs/mask probes, Boolean gates, branches, and `legalizeActionCosted`), open beyond-enum `(d4)` parity separation (`circuitWork_sourceParity_classResourceGap`, `circuitWork_nonAvailAll_scalarMask_parity_family`, `circuitWork_maskParity_family`), and tight prefix-free codec bisimulation (`8 * maxBytes` bits, closing the `+1`-byte slack). |
| **Joint memory + circuit/query work + static `codeBits` / stored-`Memory` transition charging (Obligations 19, 20, 26)** | Bundled with open quantifiers | **STILL OPEN (`#90`, `#276`):** Combining open mutable-memory separation (`Capacity.lean`) with the open circuit/query work axis (`PolyWork.lean`), charging stored-`Memory` dispatch/transition work and static `codeBits`, and compiled IR/C `CostedWith` correspondence remain open. |
| **Wiring `DeclaredPartition` / `FreezesWithWindowAt` into `FreezesOnTrial` & `NeverFinished` (Obligation 25)** | Open D1 work | **STILL OPEN:** `streamPostcondition`'s `FreezesOnTrial` and `OpenStationaryBigCampaign`'s `NeverFinished` still quantify over all-percept-memory freezing (`FreezesFrom`/`FreezesOnClass`), leaving declared-partition / fixed-window wiring open. |
| **Unified Condition `(e)` + `SmallShare 10` + `BeyondCapacity` on an executing learner (Obligations 17 & 32)** | Open D1 work | **STILL OPEN (`#276`):** `SmallShareSituatedClass` lifts into Contract 2 (`AcornVerif.SituatedBigClass`) and Day/Night `gridPerceivingFamily` discharges `PerceivingDecidesReward`, but pairing `(e)` + `SmallShare 10` (`<= 10%`) + `BeyondCapacity` on an executing learner remains open. |
| **Executing-learner `ModeBMission` on cross-slot capacity campaigns (`#276`, Obligations 5, 9, 10, 18, 22)** | Gated by Spike A | **STILL OPEN (GATED BY SPIKE A BELOW):** `v2WireFactory` proves negative `MemoryWithin` upper bounds (`v2TenDoorKernelAgent_lt_openTenDoor_loose`), while positive executing-learner `(d1)`–`(d5)` tracking/relearning awaits the Spike A pivot decision below. |

### 3.2 Exact `R2A2CapCore.lean` & `R2A2Cap.lean` Constants Inspected `[Observed]`

From `packages/acorn-primitives/AcornPrimitives/R2A2CapCore.lean` (defaults at lines `79–99`, `stepSize32`/`updateBeta32` at lines `166–170`, and `maxEmaUpdate`/`maxEmaNorm`/`applyRewNorm`/`computeDb` at lines `241–268`) and `R2A2Cap.lean` (`updateWeightSliceCosted` at lines `399–410`, `hBiasNew` at lines `422–424`, and `learnFromPrevCosted` / TD clip `0x43800000` at lines `507–512`):

| Symbol | Exact `Binary32` Hex Bits | Decimal Value | Role in Spike A |
| :--- | :---: | :--- | :--- |
| `defaultBetaMin` | `0xc1800000` | `-16.0` | Log-step-size floor for linear, nonlinear, and bias blocks |
| `stepSize32 defaultBetaMin` (`Portable.exp (-16.0)`) | **`0x33f1aade`** | `≈ 1.1253518 × 10^-7` (`1.1253517584... × 10^-7`) | Biased exponent `103` (`2^-24`); strictly `< 2^-23 ≈ 1.192 × 10^-7` |
| `defaultAlphaInitBias` / `defaultAlphaInitLin` | `0x3d800000` / `0x3b000000` | `1/16 = 0.0625` / `1/512 ≈ 0.001953` | Initial step sizes (`ln(1/16) ≈ -2.7726`, `ln(1/512) ≈ -6.2383`) |
| `defaultWeightBound` | `0x44000000` | `512.0` | Weight saturation rail (`[-512.0, +512.0]`) |
| TD clip ceiling (`learnFromPrevCosted`) | `0x43800000` | `256.0` | Projects `tdRaw` onto `[-256.0, +256.0]` |
| `defaultGamma` | `0x3f733333` | `≈ 0.95` | Steady-state `{0, 1}` discounted return reaches `1 / (1 - 0.95) = 20.0` |
| `defaultMetaStep` / `defaultItoKappa` | `0x3da3d70a` / `0x3f000000` | `≈ 0.08` / `0.5` | `dB = 0.08 * u - 0.5 * (0.08 * u)^2 ∈ [-0.0832, +0.0768]` |
| `defaultLambdaV` / `defaultOneMinusLambdaV` | `0x3c23d70a` / `0x3f7d70a4` | `≈ 0.01` / `≈ 0.99` | Exact rational sum `1 + 5 / 2^29 ≈ 1 + 9.313 × 10^-9 > 1` |
| `defaultNormMin` | `0x00800000` | `2^-126 ≈ 1.175 × 10^-38` | Smallest positive normal `Binary32`; `vNew < normMin` zeroes `maxEmaNorm` |

### 3.3 Static `Binary32` Absorption Proofs (`bv_decide` & `decide`, Off-Repo Only) `[Machine-Checked]`

Two disposable off-repository Lean `v4.37.1` probes (`<scratch>/spike-a/SpikeABvDecide.lean` using `Std.Tactic.BVDecide` and `<scratch>/spike-a/SpikeADynamic.lean` importing read-only `AcornPrimitives.R2A2Cap`, both deleted after verification) exited `0` with zero `sorry`:

1. **Universal `BitVec 32` `bv_decide` theorems (`10 / 10` passed, `RC = 0`):**
   - `alphaMin_exp_eq_103`: `expField 0x33f1aade#32 = 103#8` (unbiased `-24`).
   - `absorption_ge_1_same_sign`, `absorption_ge_4_same_sign`, `absorption_ge_8_both_signs`, `absorption_ge_16_same_sign`, `absorption_at_weightBound_full_td_range`: universally quantified over all normal `BitVec 32` words `(w, s)`, proving `expField w - expField s >= 25#8` (strictly sub-half-ULP for same-sign updates or non-power-of-2 `w`) across `|w| >= 1.0` (`|s| < 2^-24`), `|w| >= 4.0` (`|s| < 2^-22`), `|w| >= 16.0` (`|s| < 2^-20`), and `|w| >= 512.0` (`|s| < 2^-15`, exceeding `alpha_min * 256.0 ≈ 2.881 × 10^-5`, so at `w = ±512.0` same-sign updates up to `|td * x| <= 256` are absorbed, whereas opposite-sign absorption at exact power-of-2 `w = ±512.0` requires `expField w - expField s >= 26#8`, i.e., `|s| < ulp(256.0)/2 = 2^-16 ≈ 1.5259 × 10^-5`, or `|td * x| <= 135` — e.g., at `w = +512.0` [`0x44000000`], `td = -256.0`, `x = 1.0`, `s = 0xb7f1aade` has `expField w - expField s = 25#8` yet `Binary32.add(0x44000000, 0xb7f1aade) = 0x43ffffff != 0x44000000`), plus `expField w - expField s >= 26#8` (both-sign absorption even at exact powers of `2`) for `|w| >= 8.0` and `|s| < 2^-22`. **Proof-contract rule:** Full-range signed `Binary32` absorption and non-absorption claims must be proved directly over signed IEEE-754 RNE `Binary32.add` (explicitly accounting for opposite-sign power-of-2 binade boundaries) rather than inferred from an unsigned exponent-gap proxy.
   - `f32Add_absorbs_ge_4_at_twoAlphaMin`: verified against a full 64-bit shifted-significand IEEE-754 round-to-nearest-even model (`f32AddPosNormalRNE`), proving for **every** positive normal `w >= 4.0` (`0x40800000`) that `f32AddPosNormalRNE w 0x3471aade#32 = w` (exact bit-for-bit absorption at `s = 2 * alpha_min`), validated by non-short-circuited boundary theorems `f32Add_moves_w2_at_twoAlphaMin` (`2.0 + 2 * alpha_min = 0x40000001`), `f32Add_tie_to_even_absorbs_w1`, and `f32Add_tie_to_even_all_even_in_4_8`.
2. **Real `Acorn.Binary32.add` / `mul` static absorption (`by decide`, `6 / 6` passed, `RC = 0`):** Proved `step ≠ .zero ∧ w.add step = w` directly on `Acorn.Binary32` using `alphaMinConst = ⟨0x33f1aade⟩` and `x = 1.0` at `(w = 1.0, td = 0.5)`, `(w = 4.0, td = 2.0)`, `(w = 4.0, td = -1.0)`, `(w = 10.0, td = -0.5)`, `(w = 16.0, td = 8.0)`, and `(w = 512.0, td = 256.0)`.

### 3.4 Dynamic Reachability & the `hBias` Double-Lock Freezing Trap on Executing `Acorn.R2A2Cap` `[Observed]`

To check whether absorption is merely a theoretical corner case or dynamically reachable from `AgentState.initial` on `{0, 1}` binary-reward streams, we executed `Acorn.R2A2Cap.r2a2CapStep` and unmodified production `Acorn.R2A2Cap.r2a2CapWireFactory` on a 1-action zero-observation wire interface (`maxActions = 1`, `maxTokens = 0`, `maxScalars = 0`, `seed = 0`, rewards strictly in `{0.0, 1.0}`):

- **Periodic `{0, 1}` stream:** Phase 1 = `400` steps of `r = 1.0` (warming `wBias` to `16.477880`), Phase 2 = `15,000` steps of alternating `0, 1, 0, 1, ...` (settling `wBias` near `10.28`, the `0.5 / (1 - 0.95) = 10.0` equilibrium), Phase 3 = `5,000` steps of a permanent regime shift (`r = 0.0` aligned with `sign(hBias)` vs. `r = 1.0` opposing `sign(hBias)`).
- **Sign-opposing `{0, 1}` stream:** Phase 1 = `400` steps of `r = 1.0`, Phase 2 = `3,000` steps giving `r = 0.0` if `hBias > 0` else `r = 1.0`, Phase 3 = `5,000` steps of constant reward opposing `sign(hBias)`.

| Executing Learner Configuration & `{0, 1}` Stream | First Absorbed Step (`w`, `beta`) | Step Hitting `betaMin` | Phase-2 Absorbed Steps | Phase-3 Aligned Shift: Initial Consecutive Absorbed Before `firstMove` (`endW`) | Phase-3 `h`-Opposing Shift: Initial Consecutive Absorbed Before `firstMove` (`endW`, `endBeta`, `endH`) |
| :--- | :--- | :---: | :---: | :--- | :--- |
| **Linear `bankSize = 0` (`defaultBetaMin = -16.0`), Periodic alt `15k`** | **Step `10,431`** (`w = 10.282741`, `beta = -13.835308`) | **Step `12,973`** | **`4,891`** | **`27 / 5,000`** (`firstMove = 27`, `endW = 0.000000`) | **`5,000 / 5,000`** (`firstMove = none`, `endW = 10.282666` [`0x412485cd` unchanged], `endBeta = -16.0`, `h: -0.035381 -> -0.035083`) |
| **FULL production `r2a2CapWireFactory` (`bankSize = 64`, `defaultBetaMin = -16.0`), Periodic alt `15k`** | **Step `10,431`** (`w = 10.282741`, `beta = -13.835308`) | **Step `12,973`** | **`4,891`** | *(matches linear bias trajectory)* | **`5,000 / 5,000`** (`firstMove = none`, `endW = 10.282666` [`0x412485cd` unchanged], `endBeta = -16.0`, `h: -0.035381 -> -0.035083`) |
| **Linear `bankSize = 0` (`defaultBetaMin = -16.0`), Sign-opposing `3k`** | **Step `1,588`** (`w = 16.162930`, `beta = -12.212155`) | **Step `2,013`** | **`1,782`** | *(n/a)* | **`55 / 5,000`** (`firstMove = 55`, `endW = 19.999786`) |
| **Linear `bankSize = 0` (`betaMin = -10.0`, `0xc1200000`), Periodic alt `15k`** | **None** | Step `5,945` | **`0`** | **`0 / 5,000`** (`firstMove = 0`, `endW = 0.000000`) | **`0 / 5,000`** (`firstMove = 0`, `endW = 19.999786`, `endBeta = -2.525729`) |
| **Linear `bankSize = 0` (`betaMin = -8.0`, `0xc1000000`), Periodic alt `15k`** | **None** | Step `3,693` | **`0`** | **`0 / 5,000`** (`firstMove = 0`, `endW = 0.000000`) | **`0 / 5,000`** (`firstMove = 0`, `endW = 19.999786`, `endBeta = -2.525729`) |
| **Linear `bankSize = 0` (`betaMin = -8.0`, `0xc1000000`), Sign-opposing `3k`** | **None** | Step `1,117` | **`0`** | *(n/a)* | **`0 / 5,000`** (`firstMove = 0`, `endW = 19.999786`, `endBeta = -2.525729`) |

**Root-Cause Diagnosis of the Double-Lock Freezing Trap (`[Observed]` + `[Formally Argued]`):**

1. Even on a completely non-adversarial periodic `0, 1, 0, 1, ...` reward stream, `td` oscillates around `0` (`±0.486`) while the Itô correction `-0.5 * (0.08 * u)^2` in `computeDb` is strictly negative (`≈ -0.0032` per step), steadily pushing `betaBias` down into absorption by step `10,431` and hitting `defaultBetaMin = -16.0` by step `12,973` — well inside `rbeauchamp/acorn`'s `50,000`–`1,000,000`-step continual horizons.
2. When the world then shifts permanently to `r = 1.0` (`td ≈ +0.4859`, target `Q* = 20.0`), the trace `hBias = -0.035381` still has the opposite sign to `td`, so `td * hBias < 0` gives `dB = -0.0832 < 0` and pins `betaBias` at `-16.0`. Because `R2A2Cap.lean:422–424` updates `hBiasNew = hBias * (1 - effABias) + effABias * td`, at `effABias = 1.1253518 × 10^-7`, `hBias` advances toward zero by only `≈ +5.96 × 10^-8` per step (`-0.035381 -> -0.035083` across `5,000` steps). By linear rate projection `[Formally Argued]`, **`wBias` stays bit-for-bit frozen at `10.282666` (`0x412485cd`) for roughly `5.94 × 10^5` consecutive steps** before `hBias` can cross zero and allow `betaBias` to climb.
3. **Distinction from terminal `Q*` fixed-point rounding (`betaMin = -10.0` / `-8.0`):** Under `betaMin = -10.0` and `betaMin = -8.0`, both Phase 2 (`15,000` periodic steps and `3,000` sign-opposing steps) and the entire post-shift tracking regime (`|td| >= 0.05`, `firstMove = 0`) experience **`0` absorbed steps**, and `wBias` converges smoothly to `0.000000` (on `r = 0`) or `19.999786` (`0x419fff90 ≈ Q* = 20.0` on `r = 1`). Once `wBias` reaches its converged `Binary32` fixed point `0x419fff90`, residual TD error shrinks to `9.537 × 10^-6` (so even at maximum step size `etaBias = 0.08`, `stepBias = 7.629 × 10^-7 < ulp(16)/2 = 9.537 × 10^-7`), and expected terminal fixed-point rounding holds `wBias` at `0x419fff90` for the remaining converged tail of the `5,000`-step window.

### 3.5 `applyRewNorm` `sigmaR` Reachability & Stability Probe

1. **Exact `{0, 1}` (and `{-1, 0, 1}`) binary-reward trajectories `[Machine-Checked]`:** Proved by `decide` in `applyRewNorm_binary_closed` (matching `AcornVerif.V2.CsluZeroObsPart2a.applyRewNorm_from_zero` and `applyRewNorm_from_one` already in `rbeauchamp/acorn`): starting from `AgentState.initial` (`sigmaR = 0.0`), `applyRewNorm` maps `(0.0, 0.0) -> (0.0, 0.0)`, `(0.0, ±1.0) -> (1.0, ±1.0)`, `(1.0, 0.0) -> (1.0, 0.0)`, and `(1.0, ±1.0) -> (1.0, ±1.0)`. Thus **`sigmaR ∈ {0.0, 1.0}` is an exact 2-state closed invariant with zero drift**, and once the first `±1` reward arrives, `sigmaR = 1.0` (`0x3f800000`) permanently and `r_norm = r`.
2. **Non-binary `Binary32` reward scales `[Observed]`:**
   - **Bounded multi-step fixed-point ULP creep:** Because `defaultOneMinusLambdaV + defaultLambdaV = 0x3f7d70a4 + 0x3c23d70a = 1 + 5 / 2^29 > 1`, iterating `sigma_{k+1} = maxEmaUpdate(0.01, 0.99, sigma_k, s)` on constant input `r = s` exhibits `+1` ULP per-step upward creep across a subset of floats before settling at an exact fixed point. Specifically, on a coarse `6,096`-point boundary-mantissa sweep across exponents `1..254`, `254` points crept `+1` ULP in `1` step; on the denser `[1.0, 2.0)` stride-256 sweep (`32,768` points), **`3,906` points (`11.9%`)** crept on step 1, **`3,579` crept `>= 2` steps**, witness `0x3f814d00` crept **`+3` ULPs in `3` steps** (`0x3f814d00 -> 0x3f814d01 -> 0x3f814d02 -> 0x3f814d03`), and drift reached **`+14` ULPs in `14` steps** at `0x3ff00200 -> 0x3ff0020e` before hitting a fixed point. Thus non-binary `maxEmaUpdate` is bounded (no unbounded runaway) but NOT a 1-step or `0`-ULP invariant; exact `0`-ULP closure holds on `{0, 1, -1}`.
   - **Spike-then-zero persistence & subnormal suppression:** A single reward `r = 100.0` sets `sigmaR = 100.0`; `1,000` subsequent `r = 0.0` steps leave `sigmaR = 100.0` completely unchanged (because `abs32 r == .zero` skips EMA decay), shrinking a subsequent `r = 1.0` to `r_norm = 0.010100`. Subnormal rewards below `defaultNormMin = 2^-126` (tested at `2^-127`, `0x00400000`) return `r_norm = 0.0`.

### 3.6 Safe `betaMin` Rail Table & Explicit Playbook D2 Go/No-Go Pivot Decision

Evaluated directly on `Acorn.R2A2Cap.stepSize32` and `Acorn.Binary32.add` `[Observed]`:

| Candidate `betaMin` (`Binary32` Hex) | Evaluated `alpha_min = stepSize32 betaMin` (Hex) | Absorbs `(w = 4, td = 0.05)`? | Absorbs `(w = 20, td = 0.05)`? | Absorbs `(w = 20, td = 0.5)`? | Absorbs `(w = 32, td = 0.05)`? |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `-16.0` (`0xc1800000`, current default) | `1.125 × 10^-7` (`0x33f1aade`) | **YES** | **YES** | **YES** | **YES** |
| `-14.0` (`0xc1600000`) | `8.315 × 10^-7` (`0x355f3638`) | **YES** | **YES** | **YES** | **YES** |
| `-12.0` (`0xc1400000`) | `6.144 × 10^-6` (`0x36ce2a62`) | no | **YES** | no | **YES** |
| `-10.0` (`0xc1200000`) | `4.540 × 10^-5` (`0x383e6bce`) | no | no | no | no |
| `-9.0` (`0xc1100000`) | `1.234 × 10^-4` (`0x39016791`) | no | no | no | no |
| **`-8.0` (`0xc1000000`, recommended)** | **`3.355 × 10^-4` (`0x39afe108`)** | **no** | **no** | **no** | **no** |
| `-7.0` (`0xc0e00000`) | `9.119 × 10^-4` (`0x3a6f0b5d`) | no | no | no | no |
| `-6.0` (`0xc0c00000`) | `2.479 × 10^-3` (`0x3b227290`) | no | no | no | no |

> **Explicit Playbook D2 Go/No-Go Pivot Verdict:** **NO-GO** on attempting executing-learner `ModeBMission` (`L1–L4`) over unmodified `defaultBetaMin = -16.0`, and **GO WITH PIVOT** to an **Obligation-5 restricted-capacity executing learner configuration** over `{0, 1}` binary-reward campaigns — specifically linear `Swift-Sarsa` or `bankSize = 0` linear `R2A2Cap` with a justified **`betaMin >= -10.0` (recommended `betaMin = -8.0`, `0xc1000000`, `alpha_min = 0x39afe108 ≈ 3.355 × 10^-4`)**. Under `{0, 1}` rewards from `AgentState.initial`, `sigmaR ∈ {0, 1}` is already machine-checked closed (eliminating `sigmaR` unboundedness as a D2 blocker), and `betaMin = -8.0` provides an `8.8×` margin above `ulp(32.0)/2 = 2^-19 ≈ 1.907 × 10^-6` at `|td * x| = 0.05` (`0` Phase-2 and `0` initial post-shift tracking-regime absorbed steps across both periodic and adversarial `{0, 1}` streams, `firstMove = 0`, fast `hBias` sign recovery, and clean convergence to `Q*`, with only expected terminal fixed-point rounding once converged to `Q*`).

---

## Summary of Settled vs. Remaining Stage-0 Open Items

| Blueprint §9.2 / §7 Item | Pre-Check Status | Post-Check Status |
| :--- | :---: | :--- |
| **OpenAlex REST & MCP live check (§9.2 #3)** | `[Unresolved]` | **Settled `[Observed]`:** Direct REST (`https://api.openalex.org/works`) adopted Day 1 (`HTTP 200`, `0.27–0.78 s`, `0`-credit ID lookups); MCP (`https://mcp.openalex.org/mcp`) returns `HTTP 401` interactive browser OAuth 2.1 PKCE only. |
| **Lean `v4.37.1` `grind?` + `Lean.LibrarySuggestions.Default` trial (§7 Stage 0 #1)** | `[Unresolved]` | **Settled `[Observed]` + `[Machine-Checked]`:** Interactive subgoal refactoring + stripped `grind only [...]` cuts **`33.1%`** theorem proof LOC (`>= 25%` criterion cleared), passes `lake build --wfail` + Regula `v0.20.1` (`0` errors) + `AcornTools.AxiomPins` (`0` mismatches with choice-free guard); blind whole-theorem `+suggestions` rejected (`4.0%` closure, `21.6×` slowdown). |
| **Playbook D Spike A `Binary32` absorption & `sigmaR` (§9.2 #2, §7 Stage 0 #4)** | `[Unresolved]` | **Settled `[Machine-Checked]` + `[Observed]`:** **Pivot Playbook D2** off unmodified `defaultBetaMin = -16.0` (dynamically reachable absorption + `~5.94 × 10^5`-step double-lock freeze confirmed) onto Obligation-5 restricted-capacity `{0, 1}` learner with `betaMin >= -10.0` (recommended `-8.0`); `sigmaR ∈ {0, 1}` closed; D1 reconciled with `rbeauchamp/acorn` `#672`/`#674`/`#675`. |
| **`lean-lsp-mcp` live behavior on Lean `v4.37.1` `module` files (§9.2 #3)** | `[Unresolved]` | **Remains `[Unresolved]`** (explicitly excluded from zero-install checks; `lake env lean` / `lake build` confirmed as zero-dependency fallback). |
| **Pure-math-to-software proof transfer & Stage-0 Spike B `OProver-32B` (§9.2 #1)** | `[Unresolved]` | **Remains `[Unresolved]`** (tracked separately under Stage 2 / bounded model spike). |
