import Q484.Crystal.TraceAtlas

namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Algebra F ℂ]
    (E : WeierstrassCurve F) (W : WeierstrassCurve ℂ) [W.IsElliptic]

private theorem down {U : Type*} [Field U] [Algebra ℂ U] (x : U) (ht : Transcendental ℂ x) :
    letI := ((algebraMap ℂ U).comp (algebraMap F ℂ)).toAlgebra
    Transcendental F x := by
  letI := ((algebraMap ℂ U).comp (algebraMap F ℂ)).toAlgebra
  haveI : IsScalarTower F ℂ U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ht.restrictScalars (algebraMap F ℂ).injective

theorem entry75EvalBase (h : E.map (algebraMap F ℂ) = W) :
    ∃ φ : E.toAffine.FunctionField →+* W.toAffine.FunctionField,
      (∀ c, φ (algebraMap F E.toAffine.FunctionField c) =
        algebraMap ℂ W.toAffine.FunctionField (algebraMap F ℂ c)) ∧
      φ (traceGenericX E.toAffine) = traceGenericX W.toAffine ∧
      φ (traceGenericY E.toAffine) = traceGenericY W.toAffine := by
  classical
  letI : Algebra F W.toAffine.FunctionField :=
    ((algebraMap ℂ W.toAffine.FunctionField).comp (algebraMap F ℂ)).toAlgebra

  obtain ⟨A⟩ := trace_atlas W.toAffine
  have ht := trace_transcendental (A.F 0) _ A.ox
  have ht' : Transcendental F (traceGenericX W.toAffine) :=
    down (F:=F) _ ht
  have he := (equation_iff ..).mp (trace_generic_nonsingular W.toAffine).1
  have coeff (c : F) : algebraMap F W.toAffine.FunctionField c =
      algebraMap ℂ W.toAffine.FunctionField (algebraMap F ℂ c) := rfl
  obtain ⟨φ,hx,hy⟩ := trace_generic_embedding E.toAffine (traceGenericX W.toAffine)
    (traceGenericY W.toAffine) ht' (by
      simp only [coeff]
      have hc₁ : algebraMap F ℂ E.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ h
      have hc₂ : algebraMap F ℂ E.a₂ = W.a₂ := congrArg WeierstrassCurve.a₂ h
      have hc₃ : algebraMap F ℂ E.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ h
      have hc₄ : algebraMap F ℂ E.a₄ = W.a₄ := congrArg WeierstrassCurve.a₄ h
      have hc₆ : algebraMap F ℂ E.a₆ = W.a₆ := congrArg WeierstrassCurve.a₆ h
      simpa only [WeierstrassCurve.toAffine,WeierstrassCurve.map,hc₁,hc₂,hc₃,hc₄,hc₆] using he)
  exact ⟨φ.toRingHom,fun c => φ.commutes c,hx,hy⟩

#print axioms entry75EvalBase
end Q484.JointCrystal


