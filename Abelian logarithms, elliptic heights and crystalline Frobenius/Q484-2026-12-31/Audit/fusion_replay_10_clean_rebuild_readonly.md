# Q484 clean rebuild read-only audit

## Scope
- Project: Q484
- Authoritative host: `q248-r077-ondemand-02`
- Authoritative source tree: `/mnt/q248/q484-isolated-full-20261219/Q484Lean`
- Fusion audit scope: `/mnt/q248/q484-isolated-full-20261219/nero-fusion/pool-v2`
- Local audit source: `HANDOFF.md`, `full-local.json`, `fusion_receipt_manifest.md`

## Required rebuild inputs to retain

1. **Source and entry points**
   - Entire authoritative `Q484Lean` tree, including every `.lean` source file.
   - Project entry files `lakefile.toml` and `lean-toolchain`.
   - Any project-specific build/import entrypoints used by the acknowledged checkpoint.

2. **Dependency lock and compiled dependency closure**
   - `lake-manifest.json` and all dependency lock metadata.
   - The exact compiled dependency closure referenced by `full-local.json`:
     - `/mnt/q248/q484-isolated-full-20261219/Q484Lean/.lake/build/lib/lean`
     - `.lake/packages/Qq/.lake/build/lib/lean`
     - `.lake/packages/plausible/.lake/build/lib/lean`
     - `.lake/packages/mathlib/.lake/build/lib/lean`
     - `.lake/packages/proofwidgets/.lake/build/lib/lean`
     - `.lake/packages/importGraph/.lake/build/lib/lean`
     - `.lake/packages/aesop/.lake/build/lib/lean`
     - `.lake/packages/batteries/.lake/build/lib/lean`
     - `.lake/packages/LeanSearchClient/.lake/build/lib/lean`
   - Toolchain and dependency versions must be read back on GCE before clean reconstruction.

3. **Frozen inputs and certificates**
   - Frozen theorem/task inputs, common witnesses, external-condition files, and any certificate files consumed by the source.
   - Example verified input record `N1Boundary`:
     - source `/mnt/q248/q484-isolated-full-20261219/nero-fusion/live-test-20261225/N1Boundary.lean`
     - source SHA256 `41b3ff182b3981ef28e1e4e5e7f8a7e12a20e6c22324bd05cb1b843501032127`
     - version `ecf08c09b4336e366eef3e5fb8ea7e98883495af271f839cffa923337dd9f6f8`
     - output `/mnt/q248/q484-isolated-full-20261219/nero-fusion/live-test-20261225/verify-N1Boundary-3`

4. **Acceptance and provenance evidence**
   - Coverage tables and acceptance ledgers, including `accept*.tsv` and equivalent frozen coverage records.
   - Full-build and joint-import logs.
   - Axiom and external-dependency audits.
   - Independent kernel replay logs.
   - Source, `.olean`, result/receipt hashes, exact GCE command and return code.
   - Parent-chain review/sign-off and lease/writer handoff receipts.

5. **Frozen fusion infrastructure records**
   - `bridge.py` SHA256 `7400aa9632fbaa2b0542439cfe0d7011fc187bcee500bfc9baf034e7649a743f`
   - `pool.py` SHA256 `4721c58ee7416ae662c6be2bb34592d81cc59ece12971833631781bd6a993c0c`
   - `lanes.py` SHA256 `cae4e049e2ea69e65a106c81d77a7b3d21b0fb437359bb19acdad3b4e41ee006`
   - `handoff_merger_v2.py` SHA256 `22f4204393a5ed2eaedb38162a36293316ab22a82dd25afd9d554558ea9709b7` is simulation evidence only and does not establish production writer authority.

## Acceptance gate for clean rebuild

A candidate remains `待核` until the same frozen version has matching source SHA, generated `.olean` SHA where applicable, result/receipt SHA, strict verifier return code 0, exact theorem declaration, dependency/audit record, and signed parent-chain review. Registration, inventory counts, or documentation alone do not establish acceptance.

## Retention and deletion rule

Do not delete source, inputs, locks, current build artifacts, unmerged drafts, receipts, or unique audit evidence. A file may be removed only after confirming it has no active lease or process, has no unique evidence, and is reproducible from the authoritative source plus verified backup. The authoritative tree and unique writer must be checked before any clean rebuild or cleanup.

## Verification status

This file records a read-only audit based on local handoff materials. The exact remote contents of `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and the full acceptance ledger still require GCE read-back. No Lean command was run locally and no project file was modified.
