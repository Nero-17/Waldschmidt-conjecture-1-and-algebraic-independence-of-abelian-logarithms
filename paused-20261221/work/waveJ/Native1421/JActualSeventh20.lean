import Q484.Height.BernardiActualLog
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]

theorem seventh20BernardiLocalKernel (origin : BernardiOrigin W p) :
    ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
      bernardiActualLog W p d (bernardiActualPoint W p A) = 0 → A = 0 := by
  filter_upwards [(bernardi_actual_log W p d origin).2] with A hA he
  by_contra ha
  obtain ⟨b,_,_,hw⟩ := hA ha
  rw [he, BernardiAnalytic.zero_w, zero_mul] at hw
  exact (neg_ne_zero.mpr one_ne_zero) hw.symm

theorem seventh20BernardiLocalInjective (origin : BernardiOrigin W p)
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (agree : ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
      z A = bernardiActualLog W p d (bernardiActualPoint W p A)) :
    ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
      ∀ B C, B - C = A → z B = z C → B = C := by
  filter_upwards [seventh20BernardiLocalKernel W p d origin, agree] with A hA h
  intro B C hdiff he
  apply sub_eq_zero.mp
  rw [hdiff]
  apply hA
  rw [← h, ← hdiff, map_sub, he, sub_self]

end Q484.Height
