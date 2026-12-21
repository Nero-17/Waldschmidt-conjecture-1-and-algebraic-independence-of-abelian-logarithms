import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
  [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ}
  {E : PrimitiveSystem R B U L} {I : Ideal U} {h : DividedPowers I}
  {pos : 0 < N} {hN : (N : U) = 0}

theorem TraceChartSystem.integral_primitive (P : TraceChartSystem E I h pos hN)
    (i : L) (w : Ω[B⁄R]) :
    ∃ F : U[X], traceTruncForm hN (P.atlas.path i) w = AdjoinRoot.mk (X^N : U[X]) F ∧
      pdIntegral 0 F 0 = 0 ∧
      (∀ k : ℕ, pdIntegral 0 F (k+1) = F.coeff k * (k.factorial : U)) ∧
      ∀ j : L, E.integral i j w =
        pdEvaluate h (P.atlas.ev i j (AdjoinRoot.root _)) (pdIntegral 0 F) -
        pdEvaluate h (P.atlas.ev i i (AdjoinRoot.root _)) (pdIntegral 0 F) := by
  obtain ⟨F,hF⟩ : ∃ F : U[X], traceTruncForm hN (P.atlas.path i) w =
      AdjoinRoot.mk (X^N : U[X]) F := by
    generalize traceTruncForm hN (P.atlas.path i) w = x
    induction x using AdjoinRoot.induction_on with
    | ih F => exact ⟨F,rfl⟩
  refine ⟨F,hF,rfl,?_,?_⟩
  · intro k
    change (taylor (0 : U) F).coeff k * (k.factorial : U) = _
    simp
  · intro j
    rw [P.ei,TracePathAtlas.integral,tracePathIntegral,LinearMap.comp_apply,
      LinearMap.restrictScalars_apply,hF,traceTruncBetween,LinearMap.sub_apply,
      trace_trunc_integral_mk,trace_trunc_integral_mk,P.atlas.zero]
    rfl

#print axioms TraceChartSystem.integral_primitive
end Q484.Crystal
