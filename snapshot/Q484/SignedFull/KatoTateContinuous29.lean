import Q484.SignedFull.KatoTateActual28
namespace Q484.Signed
open Q484.Height

theorem katoTateContinuous29 (p : ℕ) (G E : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup E] [TopologicalSpace E] [DistribMulAction G E] [ContinuousSMul G E]
    [DistribMulAction G (katoTateActual28 p E)]
    (proj : ∀ (g : G) (x : katoTateActual28 p E) n,
      katoTateProj28 p E n (g • x) = g • katoTateProj28 p E n x) :
    ContinuousSMul G (katoTateActual28 p E) := by
  constructor
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  apply continuous_induced_rng.mpr
  change Continuous (fun z : G × katoTateActual28 p E =>
    katoTateProj28 p E n (z.1 • z.2))
  simp only [proj]
  have ev : Continuous (fun t : katoTateActual28 p E => katoTateProj28 p E n t) :=
    continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)
  exact continuous_fst.smul (ev.comp continuous_snd)

#print axioms katoTateContinuous29
end Q484.Signed
