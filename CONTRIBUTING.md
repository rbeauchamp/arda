# Contributing to arda

Thank you for helping improve `arda`. `arda` is an open autonomous research toolkit, scientific-method discipline, and public lab notebook governed by [INTENT.md](INTENT.md) and its formal [Conceptual Domain Model](docs/concepts/domain-model.md).

## Plain-English Guide to What Belongs Here

We separate stable public rules from evolving research practice so the project stays useful even as models, tools, and workflows change rapidly:

- **Stable public contract (`INTENT.md` and `docs/concepts/domain-model.md`):** What `arda` guarantees — honest prior-art reading, strict isolation, blind review, truthful negative results, and human control over irreversible boundaries. Keep these documents free of specific models, tools, languages, or implementation mechanics.
- **Research syntheses and lab notebook (`docs/research/`):** Primary-source literature reviews, tool comparisons, architectures, statistical protocols, discovery playbooks, and honest negative lessons — always marking unread sources explicitly rather than guessing from abstracts or titles.
- **Earned control-plane software (future Stage 1+):** Added only when measured operational friction justifies it, written in Lean 4 with a pure formally checked core and a minimal shell rather than relying on unit tests as correctness evidence.

## Local Checks Before Opening a Pull Request

Run the repository hygiene, link, and policy check from the repository root:

```sh
sh scripts/check-docs.sh
```

This check verifies:
1. All required contract and governance files are present and no conflicting root intent files exist.
2. Zero machine-local filesystem paths or local file URIs appear in tracked documents or configuration.
3. Zero raw HTML block tags appear outside fenced code blocks in Markdown files.
4. Every local relative Markdown link resolves to an existing file or directory.
5. Zero forbidden test files or directories exist (`policy: forbid`).

## Verification & Proof Standard (When Software Is Added)

When custom control-plane software is introduced in future stages:

- Author all general-purpose logic in **Lean 4** using a pure functional core (zero I/O, immutable algebraic types, machine-checked proofs) separated from a minimal logic-free shell.
- Enforce zero `sorry`, zero custom axioms, zero `unsafe`/`partial`/panic bypasses via [`rbeauchamp/regula`](https://github.com/rbeauchamp/regula), formal intent adequacy via [`rbeauchamp/lean-intent`](https://github.com/rbeauchamp/lean-intent), and zero-comment Lean checks via [`rbeauchamp/lean-no-comments`](https://github.com/rbeauchamp/lean-no-comments).
- Never submit unit, mock, or scenario test suites as correctness evidence.

## Pull Request & Commit Conventions

- **Signed commits:** Every commit on `main` must carry a verified GPG or SSH signature (`git commit -S`).
- **Conventional Commits:** Use concise Conventional Commit PR titles (`feat:`, `fix:`, `docs:`, `refactor:`, `ci:`, `chore:`), which become squash-merge commit messages on `main`.
- **No AI co-author trailers:** Omit `Co-Authored-By:` trailers naming models or assistants; disclose AI assistance factually in the PR description where relevant.
- **Pull request template:** Keep all four headings in [`.github/pull_request_template.md`](.github/pull_request_template.md) (`# Mission accounting`, `# Decisions`, `# Accepted risk`, `# Root cause (defect fixes only)`), writing one line per paragraph and list item (no hard line wraps).
- **Public custody hygiene:** Never include machine-local paths, credentials, private repository names, or confidential blind-holdout raw payloads in commits, issues, or PRs.
- **Security & conduct:** Report security vulnerabilities or boundary escapes privately per [SECURITY.md](SECURITY.md), and follow [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).
