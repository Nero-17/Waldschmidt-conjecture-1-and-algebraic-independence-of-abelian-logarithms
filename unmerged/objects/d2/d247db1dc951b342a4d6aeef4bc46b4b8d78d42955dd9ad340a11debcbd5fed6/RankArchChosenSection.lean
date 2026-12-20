import Q484.HeightFull.ActionMilneSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
  {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
  {π : T ⟶ C.variety} [IsMonHom π] [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K}

theorem rankArchChosenSection {r : C.pointsOver ℂ} (m : ActionMilneModel π e r) :
    actionMilneSection m ≫ π = vectorOpenMap C m.Uₐ := by
  letI : IsOpenImmersion m.i.left := m.inst3
  letI : IsOpenImmersion m.eU := m.inst7
  letI : IsOpenImmersion m.eV := m.inst11
  have hu := (action_local_over_unit π m.i m.complement m.charts m.eU m.hU m.zU).exists.choose_spec.1
  have hv := (action_local_over_unit π m.i m.complement m.charts m.eV m.hV m.zV).exists.choose_spec.1
  have ho := ((actionOriginLift C m.U₀).mp m.hzero).choose_spec
  unfold actionMilneSection
  apply action_normalize_section π _ _ hu
  let o := ((actionOriginLift C m.U₀).mp m.hzero).choose
  let v := (action_local_over_unit π m.i m.complement m.charts m.eV m.hV m.zV).exists.choose
  exact (Category.assoc o v π).trans ((congrArg (fun x => o ≫ x) hv).trans ho)

#print axioms rankArchChosenSection
end Q484.HeightFull
