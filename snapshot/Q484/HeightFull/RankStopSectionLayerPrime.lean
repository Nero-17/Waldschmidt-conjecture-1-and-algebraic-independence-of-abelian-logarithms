import Q484.HeightFull.RankStopCoprime

namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Filter

theorem rankStopSectionLayerPrime {κ : Type} [Fintype κ] [DecidableEq κ] {base : κ} {h : κ → ℂ}
    {b p k₁ : ℕ} [hp : Fact p.Prime] {N seq j q : ℕ → ℕ} {forms : ℕ → Set (κ → ℤ)}
    (hb : 0 < b) (growth : Tendsto N atTop atTop)
    (sample : ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (scaledPool b j t) (q t) ∧
      ConditionedAt base h (forms t) (scaledPool b j t) p k₁ (N t) (q t)) :
    ∀ᶠ t in atTop, ¬p ∣ seq t ^ k₁ :=
  (rankStopCoprime hb hp.out.pos growth sample).mono fun _ hc =>
    hp.out.coprime_iff_not_dvd.mp hc

#print axioms rankStopSectionLayerPrime
end Q484.Height
