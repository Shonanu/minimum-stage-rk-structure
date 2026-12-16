import RKRank
import Lean.Util.CollectAxioms

#check RK79.rooted_rank8
#check RK79.barrier200
#check RK79.Tableau.eleven
#check RK79.Direct.rooted_rank

#print axioms RK79.Tree.count200
#print axioms RK79.order8_iff_rooted
#print axioms RK79.Tableau.order8_iff
#print axioms RK79.Tableau.rank_eq85
#print axioms RK79.rank_ge_eleven
#print axioms RK79.rooted_rank8
#print axioms RK79.stages_ge_eleven
#print axioms RK79.barrier200
#print axioms RK79.full_eleven
#print axioms RK79.D_one8
#print axioms RK79.Tableau.eleven
#print axioms RK79.Direct.rank_ge_nine
#print axioms RK79.Direct.rooted_rank

open Lean

-- Inspect the kernel dependencies of the public theorems, including proofs.
-- The old contradiction proof remains available in the imported library.
private partial def visitRK (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify fun seen => seen.insert n
  let some info := env.checked.get.find? n | return
  let visitExpr (e : Expr) := e.getUsedConstants.forM fun dep => do
    if (`RK79).isPrefixOf dep then visitRK env dep
  visitExpr info.type
  match info with
  | .thmInfo v => visitExpr v.value
  | .defnInfo v => visitExpr v.value
  | .opaqueInfo v => visitExpr v.value
  | _ => pure ()

run_meta do
  let env ← getEnv
  for root in [`RK79.Direct.rooted_rank, `RK79.rooted_rank8, `RK79.barrier200,
      `RK79.Tableau.eleven] do
    let (_, seen) := (visitRK env root).run {}
    for ax in (← collectAxioms root) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {root}"
    for old in [`RK79.Low, `RK79.rank_ge_nine, `RK79.multiImpossible, `RK79.Single.impossible] do
      if seen.contains old then
        throwError "Dependency on {old} in {root}"
    if root == `RK79.Direct.rooted_rank then
      for dep in [`RK79.Direct.Single.singleRank, `RK79.Direct.multiRank] do
        unless seen.contains dep do
          throwError "Missing direct branch {dep}"
    else
      for dep in [`RK79.Order8.certS1, `RK79.Order8.certS2, `RK79.Order8.certS3,
          `RK79.Order8.certM1, `RK79.Order8.certM2, `RK79.Order8.certM3,
          `RK79.Order8.certM4, `RK79.Order8.certM5] do
        unless seen.contains dep do
          throwError "Missing certificate {dep} in {root}"
    logInfo m!"Dependency audit passed for {root}"
