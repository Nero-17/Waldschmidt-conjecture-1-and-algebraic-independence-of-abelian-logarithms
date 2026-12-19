import Q484.CrystalFull.TransportAugmentedRead

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
  [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ}
  {E : PrimitiveSystem R B U L} {I : Ideal U} {d : DividedPowers I}
  {pos : 0 < N} {hs : (N : U) = 0}

theorem torsorEndpoint21 (H : TraceChartSystem E I d pos hs) (k i j : L)
    (ω : Ω[B⁄R]) (f : ℕ →₀ U) (c : U)
    (hdf : pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0)
    (hi : pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = c) :
    pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = c - E.integral i j ω := by
  obtain ⟨F,hF,hz,hc,_⟩ := H.integral_primitive k ω
  have hJ : pdDiff (pdIntegral 0 F) = PDSeries.embed F := by
    ext m
    rw [pdDiff_apply,hc,PDSeries.embed_apply]
  rw [hF,PDSeries.truncEmbed_mk] at hdf
  have same := pdConstantEndpoint d (H.atlas.mem k i) (H.atlas.mem k j) (f + pdIntegral 0 F)
    (by rw [map_add,hJ,hdf])
  rw [map_add,map_add,hi] at same
  have e := H.integral_primitive_unique k i j ω F hF (pdIntegral 0 F) hz hc
    (pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) (pdIntegral 0 F) -
     pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) (pdIntegral 0 F)) rfl
  rw [← e,sub_sub_eq_add_sub]
  exact (sub_eq_iff_eq_add.mpr same).symm

#print axioms torsorEndpoint21
end Q484.CrystalFull
