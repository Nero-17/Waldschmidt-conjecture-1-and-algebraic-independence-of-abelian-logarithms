import Q484.CrystalFull.TransportPrimitiveEvaluate

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
  [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ}
  {E : PrimitiveSystem R B U L} {I : Ideal U} {h : DividedPowers I}
  {pos : 0 < N} {hN : (N : U) = 0}

theorem TraceChartSystem.integral_primitive_unique (P : TraceChartSystem E I h pos hN)
    (k i j : L) (w : Ω[B⁄R]) (F : U[X])
    (hF : traceTruncForm hN (P.atlas.path k) w = AdjoinRoot.mk (X^N : U[X]) F)
    (J : ℕ →₀ U) (hz : J 0 = 0)
    (hc : ∀ m : ℕ, J (m+1) = F.coeff m * (m.factorial : U))
    (u : U) (hu : u =
        pdEvaluate h (P.atlas.ev k j (AdjoinRoot.root _)) J -
        pdEvaluate h (P.atlas.ev k i (AdjoinRoot.root _)) J) :
    u = E.integral i j w := by
  have he : J = pdIntegral 0 F := by
    ext m
    cases m with
    | zero => exact hz
    | succ m =>
      rw [hc]
      change _ = (taylor (0 : U) F).coeff m * (m.factorial : U)
      simp
  have endpoint (l : L) : E.integral k l w =
      pdEvaluate h (P.atlas.ev k l (AdjoinRoot.root _)) J -
      pdEvaluate h (P.atlas.ev k k (AdjoinRoot.root _)) J := by
    rw [P.ei,TracePathAtlas.integral,tracePathIntegral,LinearMap.comp_apply,
      LinearMap.restrictScalars_apply,hF,traceTruncBetween,LinearMap.sub_apply,
      trace_trunc_integral_mk,trace_trunc_integral_mk,P.atlas.zero,he]
    rfl
  have tri : E.integral k j w = E.integral k i w + E.integral i j w := by
    rw [P.ei,P.atlas.integral_triangle h pos hN k i j,LinearMap.add_apply]
  apply add_left_cancel (a := E.integral k i w)
  rw [← tri,endpoint,endpoint,hu]
  abel

#print axioms TraceChartSystem.integral_primitive_unique
end Q484.Crystal
