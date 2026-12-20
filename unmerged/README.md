# Q484 source recovery

These are unmerged source snapshots. The baseline files outside this directory remain at the previous project version. No successful build is asserted for the drafts.

Each sources-NN.json map (decompress .gz first where applicable) maps a numbered source root and relative filename to a file path from the repository root. Copy the referenced bytes to the relative filename in a separate empty directory for each numbered root. Do not combine roots by basename. Repeated paths may use the same stored file. The objects directory uses SHA-256 digests of the original bytes.

For the GCE02 full project select prefix 11/Q484Lean/ from sources-02.json and strip that prefix. Preserve lean-toolchain, lakefile and lake-manifest.json together. Root 9 contains the historical accept1712 snapshot. Root 14 contains incremental checks and candidates. The local folder preserves drafts by team. The tmp01 and tmp02 folders contain additional temporary Lean inputs.

On an authorized Google Cloud VPS only, restore the pinned dependencies and run lake build from the restored project root. Check the intended root imports and audit targets separately. The draft directories are independent overlays and must be reviewed against their own imports before integration.
