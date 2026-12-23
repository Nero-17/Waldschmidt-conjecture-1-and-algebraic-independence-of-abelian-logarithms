# Q484 source audit · 2026-12-23

Waldschmidt conjecture 1 and algebraic independence of abelian logarithms

This snapshot preserves work in progress. The unit of the inventory is a submitted module. Historical checks apply to individual revisions, including conditional proofs. No whole-paper acceptance is claimed.

| Evidence | Modules |
| --- | ---: |
| Source bytes matched to submission SHA-256 | 1268 |
| Matching historical success record | 1266 |
| Recorded handoff | 1147 |
| Pending review | 119 |
| Pending verification | 2 |
| Handed off with a direct import still awaiting handoff | 7 |
| Handed off with any such upstream import, including direct imports | 36 |

Success record unconfirmed for JMapBridgeN6AtlasInversePush, JMapBridgeN6AtlasNormContinuity.

The isolated cases N9VerifyE19 and N9VerifyShift require independent review. N9VerifyE19 has a historical handoff. The latest two submissions listed above have no matching success record. Three historical path-check probes with machine-specific absolute paths were excluded. All current submissions are present.

## Reading the files

- [inventory.tsv](inventory.tsv) lists the submitted modules with exact digests, historical evidence and review flags. [current](current/) holds their original bytes under logical module names. The handoff column records the old review state. The isolated and warning columns take precedence when reusing a proof.
- The import check follows named imports within the submitted set. External imports and actual parameter instantiations need separate examination. Source flags are a text screen only. Historical success requires a matching module and source digest in a frozen batch and a successful check record. This audit did not rerun Lean.
- [paths.tsv.gz](paths.tsv.gz) maps 403938 source and toolchain paths to payloads. Collections are separate historical or working trees. Retain their boundaries. The archive includes superseded drafts and diagnostic sources.
- [sources.tar.gz](sources.tar.gz) stores additional original content by SHA-256. Extract into an empty directory. For each desired collection, copy the indicated payload from the extracted objects directory or this snapshot into its relative path in a fresh tree. Verify SHA-256 before using it. Decompress the paths table first if its name ends in .gz. Validate paths before writing and inspect historical code before building.
- [SHA256SUMS](SHA256SUMS) covers all other files in this dated directory, including the source archive. The previous snapshot and earlier Git branches remain available.

Full acceptance requires a line-by-line paper coverage review, actual upstream inputs in place of provisional hypotheses, a same-version build and joint import, axiom and external reference checks, independent kernel replay and a clean rebuild from Git.
