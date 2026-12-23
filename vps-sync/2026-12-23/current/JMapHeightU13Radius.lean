import Q484.Height.BernardiDisc
import Q484.Signed.SigmaPrimitiveRadius
namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

theorem u13_radius (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] {E : WeierstrassCurve K}
    {P : PowerSeries K} (d : SigmaFormalChart E P)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    (∀ n : ℕ, 0 < n → ‖(n : K)⁻¹‖ = (p : ℝ) ^ multiplicity p n) ∧
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 →
      Summable (fun n => ‖coeff n (bernardiPrimitive (bernardiPrimitive (-P))) * z^n‖) ∧
      bernardiSum P z ≠ 0 ∧ SeriesValue z (bernardiSeries P) (bernardiSum P z) ∧
      ∀ A, d.atPoint z A → SeriesValue z (1 + X^2*P) (z^2*sigmaPointX A) := by
  constructor
  · intro n hn
    have he : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
      simpa only [map_natCast] using (norm_algebraMap' K (n : ℚ_[p]))
    rw [norm_inv, he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne'),
      Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  · obtain ⟨_,_,_,_,_,h⟩ := d.bounds p h1 h3
    obtain ⟨C,D,_,hd,hb⟩ := bernardi_primitive_radius p (x := P) h
    have small : ∀ᶠ z : K in 𝓝 0, ‖z‖ * D < 1 :=
      (show Continuous (fun z : K => ‖z‖ * D) by fun_prop).continuousAt
        |>.eventually (gt_mem_nhds (by simp))
    filter_upwards [small,bernardi_disc_values p d h1 h3] with z hz hs
    intro hne
    exact ⟨sigma_absolute hd.le (a := fun n =>
      coeff n (bernardiPrimitive (bernardiPrimitive (-P)))) hb hz,hs hne⟩
end Q484.Height
