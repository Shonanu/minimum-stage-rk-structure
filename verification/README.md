# Verification logs (16 December 2026)

These files record an independent check of the Lean projects in [`../lean`](../lean), in the layout of this
repository.

**Environment**
- Linux, 2 cores.
- The Lean `v4.37.0-rc2` toolchain from the official GitHub release, which includes `leanchecker`,
  `leanexport` and `nanoda_bin` (nanoda 0.4.31).
- Mathlib at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Every dependency was at its revision in
  `lake-manifest.json`. Mathlib and its dependencies came from the from-source build made for rk79-structure
  on 13 December; no binary cache was used.

**Inputs**
- Before the build, `lean/RK79` matched `lean/RK79/SHA256SUMS`.
- `lean/RK79` is byte-identical to `lean/` in rk79-structure at commit `ef605e6`.

| File | Command (run inside `lean/RKRank`) | Result |
|---|---|---|
| `build_log.txt` | `lake build` | `Build completed successfully (3965 jobs)`, with no warnings or errors |
| `audit_output.txt` | `lake env lean Audit.lean` | The main signatures. Axioms are only `propext`, `Classical.choice` and `Quot.sound`. "Dependency audit passed" for all four public results |
| `check_statements_output.txt` | `lake env lean CheckStatements.lean` | The four restated results compile, with the same three axioms. The direct order-7 proof reaches none of `RK79.rooted_rank`, `RK79.rank_ge_nine`, `RK79.Low`, `RK79.Single.impossible`, `RK79.multiImpossible`. The order-8 proof reaches all eight certificates |
| `leanchecker_output.txt` | `LEAN_NUM_THREADS=2 lake env leanchecker --verbose RKRank` | All 34 RKRank modules replayed, exit 0 |
| `nanoda_output.txt` | Export (command below), then `nanoda_bin nanoda_config.json` | `Checked 19582 declarations with no errors`, with the statements printed by nanoda itself |
| `nanoda_control_output.txt` | The same check on a copy of the export with one number changed (line 134326: `"natVal":"11"` → `"natVal":"123457"`) | Rejected: `assertion failed: self.def_eq(u, v)`, exit 101 |

The export command, run inside `lean/RKRank`:

    lake env leanexport RKRank -- RK79.rooted_rank8 RK79.Tableau.eleven RK79.Direct.rooted_rank \
      RK79.barrier200 RK79.order8_iff_rooted RK79.Tableau.barrier8 > rkrank_export.ndjson

The export is about 199 MB and is not included. That command recreates it, and `export_sha256.txt` gives
its SHA-256 for comparison.

`nanoda_config.json` allows only the three standard axioms, and any other axiom aborts the run. The control
shows that nanoda checks proofs, not only statements.

`CheckStatements.lean` was written separately from the formalization. It states the results using only
RK79's rooted-tree definitions (`Rooted`, `size`, `gamma`, `psi`) and Mathlib, so a mismatch between a formal
statement and its claimed meaning would make it fail to compile.
