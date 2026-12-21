import Q484.CrystalFull.TransportTorsorVertical25
namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem transport_torsor_vertical_source25 {K : Type*} [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (Q : E.toAffine.Point) (hQ : Q ≠ 0) (c : K) :
    (E.map (algebraMap K E.toAffine.FunctionField)).toAffine.Equation
      (traceGenericX E.toAffine) (traceGenericY E.toAffine) ∧
    traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField c ≠ 0 ∧
    chordEquations (E.map (algebraMap K E.toAffine.FunctionField))
      (traceGenericX E.toAffine) (traceGenericY E.toAffine)
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine Q false))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine Q true))
      (A.τ Q (traceGenericX E.toAffine)) (A.τ Q (traceGenericY E.toAffine)) := by
  obtain ⟨u,w,ou,ow,eq,_⟩ := Q484.Signed.sigma_laurent_long E.toAffine
  obtain ⟨f,fu,fw⟩ := trace_generic_embedding E.toAffine u w
    (trace_transcendental (AlgHom.id K (LaurentSeries K)) u ou) eq
  refine ⟨?_,?_,?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    apply (show Function.Injective f from f.injective)
    simp only [map_add,map_mul,map_pow,fu,fw,WeierstrassCurve.map,AlgHom.commutes]
    exact eq
  · exact sub_ne_zero.mpr (trace_ne_constant_of_order_ne_zero f
      (x := traceGenericY E.toAffine) (by rw [fw,ow]; norm_num) _)
  · cases Q with
    | zero => exact (hQ rfl).elim
    | some x y u => exact trace_atlas_chord A x y u

#print axioms transport_torsor_vertical_source25
end Q484.Crystal
