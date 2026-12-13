/-
  AuditAxioms.lean -- machine audit of the Block 3D-2 formalization.

  For EVERY declaration in the namespace `YM.Wall3D2` (including the helper namespace
  `YM.Wall3D2.Aux`) the axiom closure is computed with `Lean.collectAxioms` and compared to the
  standard list `[propext, Classical.choice, Quot.sound]`.  Elaboration of this file FAILS
  (error, non-zero exit) if any declaration depends on `sorryAx`, on `Lean.ofReduceBool`
  / `Lean.trustCompiler` (i.e. `native_decide`), or on any custom axiom.
-/
import Wall3D2Spec

open Lean Elab Command

elab "#audit_namespace " ns:ident : command => do
  let env ← getEnv
  let root := ns.getId
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc c _ =>
    if root.isPrefixOf c then acc.push c else acc
  let names := names.qsort (fun a b => a.toString < b.toString)
  let mut bad : Array (Name × Array Name) := #[]
  let mut nThm : Nat := 0
  let mut nAx : Nat := 0
  for c in names do
    match env.find? c with
    | some (.thmInfo _) => nThm := nThm + 1
    | some (.axiomInfo _) => nAx := nAx + 1
    | _ => pure ()
    let axs ← collectAxioms c
    let extra := axs.filter (fun a => !allowed.contains a)
    if !extra.isEmpty then bad := bad.push (c, extra)
  if nAx > 0 then throwError "AUDIT FAILED: {nAx} axiom declaration(s) inside {root}"
  if !bad.isEmpty then throwError "AUDIT FAILED: non-standard axioms: {bad}"
  logInfo m!"AUDIT OK: {names.size} declarations ({nThm} theorems) in {root}; \
    0 sorry, 0 custom axioms, 0 native_decide; \
    every axiom closure ⊆ [propext, Classical.choice, Quot.sound]"

#audit_namespace YM.Wall3D2

#print axioms YM.Wall3D2.B4_deriv2
#print axioms YM.Wall3D2.cos_series_B4
#print axioms YM.Wall3D2.Pgpy_center
#print axioms YM.Wall3D2.Pgpy_zn
#print axioms YM.Wall3D2.hessGPY_eigen
#print axioms YM.Wall3D2.hessGPY_neg_def
#print axioms YM.Wall3D2.hessDT_eigen
#print axioms YM.Wall3D2.gammaLoc_su2
#print axioms YM.Wall3D2.gammaLoc_su3
#print axioms YM.Wall3D2.local_threshold
#print axioms YM.Wall3D2.sum_csc_sq
#print axioms YM.Wall3D2.sin_sq_lower
#print axioms YM.Wall3D2.su2_global_threshold
#print axioms YM.Wall3D2.su2_local_lt_global
#print axioms YM.Wall3D2.su3_certificate
#print axioms YM.Wall3D2.su3_split_value
#print axioms YM.Wall3D2.su3_global_threshold
#print axioms YM.Wall3D2.su3_local_lt_global
#print axioms YM.Wall3D2.abs_tr_sq_eq_adj
#print axioms YM.Wall3D2.mixed_action_quadratic
#print axioms YM.Wall3D2.cycleLap_eigen
#print axioms YM.Wall3D2.prod_mass_sq
#print axioms YM.Wall3D2.monopole_fractions
#print axioms YM.Wall3D2.massSq_su3
#print axioms YM.Wall3D2.massSq_su4
#print axioms YM.Wall3D2.massSq_su6
#print axioms YM.Wall3D2.rg_exponent
#print axioms YM.Wall3D2.rg_two_loop_exponent
#print axioms YM.Wall3D2.twoLoopMap_hasDerivAt
#print axioms YM.Wall3D2.twoLoop_breakdown
#print axioms YM.Wall3D2.twoLoop_deriv_neg
