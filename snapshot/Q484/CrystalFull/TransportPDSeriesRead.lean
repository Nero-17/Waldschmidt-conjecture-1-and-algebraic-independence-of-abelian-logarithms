import Q484.CrystalFull.TransportPDSeries

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
  [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ}
  {E : PrimitiveSystem R B U L} {I : Ideal U} {h : DividedPowers I}
  {pos : 0 < N} {hN : (N : U) = 0}

theorem TraceChartSystem.integral_pd_series (P : TraceChartSystem E I h pos hN)
    (k i j : L) (w : Ω[B⁄R]) (J : ℕ →₀ U)
    (hd : PDSeries.d J = PDSeries.truncEmbed pos hN (traceTruncForm hN (P.atlas.path k) w))
    (hz : J 0 = 0) (u : U) (hu : u =
        pdEvaluate h (P.atlas.ev k j (AdjoinRoot.root _)) J -
        pdEvaluate h (P.atlas.ev k i (AdjoinRoot.root _)) J) :
    u = E.integral i j w := by
  obtain ⟨F,hF,_⟩ := P.integral_primitive k w
  refine P.integral_primitive_unique k i j w F hF J hz ?_ u hu
  intro m
  rw [hF,PDSeries.truncEmbed_mk] at hd
  exact (congrArg (fun a : ℕ →₀ U => a m) hd).trans (PDSeries.embed_apply F m)

#print axioms TraceChartSystem.integral_pd_series
end Q484.Crystal
