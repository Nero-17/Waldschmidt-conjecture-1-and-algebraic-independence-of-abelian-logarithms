import Q484.HeightFull.HValueShiftB
import Q484.HeightFull.ShiftBDerivative
import Q484.HeightFull.HJetComplexInitial
namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk Filter Topology PowerSeries
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency true

theorem shift_b_period (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    {z : ℂ} (t : ℂ) (hs : S z ≠ 0)
    {K L : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
    (f : K →+* ℂ) (g : K →+* L) (F : PowerSeries K)
    (hf : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q))
    {x y b : ℕ → K} {g₂ : K} (jet : HJet x y b g₂)
    (hg : f g₂ = Λ.g₂)
    (hx : f (x 0) = Λ.weierstrassP z) (hy : f (y 0) = Λ.derivWeierstrassP z)
    (hb : f (b 0) = t - ζ z)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (v q xq yq : L) (hn : q ≠ 0) (hne : g (x 0) ≠ xq)
    (hX : ‖g (x 0)‖ ≤ (p:ℝ)^3) (hY : ‖g (y 0)‖ ≤ ((p:ℝ)^3)^2)
    (hB : ‖g (b 0)‖ ≤ (p:ℝ)^3) (hG : ‖g g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (hF : ∀ n, ‖coeff n (PowerSeries.map g F)‖ ≤ (p:ℝ)^n)
    (ha : Specializes q ((p:ℝ)^5) (PowerSeries.map g F) (q^2*xq))
    (hβ : Specializes q ((p:ℝ)^5) (C (-2) * ySeries (PowerSeries.map g F)) (q^3*yq)) :
    jetShiftB (g ∘ b) q v 0 = g (b 0) + v - q⁻¹ -
      hValue (derivative (sigmaLog (PowerSeries.map g F))) q -
      (g (y 0)-yq)/(2*(g (x 0)-xq)) := by
  have hz := (short_sigma_near d).mono dz
  have kernel := shortSeries_logFibre_period Λ d simple zero dz t hs jet f hg hx hy hb
  have form := short_b_form d hz z t hs hf (short_actual_series d hz hf).1 kernel
  have he : PowerSeries.map f (C 2 * (X^2*C (x 0) - F) *
      (X * (derivative (hJetKernel x (b 0)) - derivative (sigmaLog F) - C (-(b 0))) - C 1)) =
      PowerSeries.map f (X^3*C (y 0) - C (-2) * ySeries F) := by
    simp only [map_mul,map_sub,map_pow,map_ofNat,map_one,map_neg,PowerSeries.map_C,
      PowerSeries.map_X,map_sigma_derivative,series_y_map,hx,hy,hb]
    rw [series_derivative_map]
    simpa only [map_neg,map_ofNat,map_one] using form
  have trans := series_transfer f g he
  simp only [map_mul,map_sub,map_pow,map_ofNat,map_one,map_neg,PowerSeries.map_C,
    PowerSeries.map_X,map_sigma_derivative,map_kernel_derivative,series_y_map] at trans
  apply hValue_shift_b (K := hJetKernel (g ∘ x) (g (b 0))) v hn hne ha hβ
    (kernel_derivative_specializes p (jet.transport g) hX hY hB hG hq)
    (sigma_derivative_specializes p _ hF hq)
  simpa only [map_neg,map_ofNat,map_one,Function.comp_apply] using trans
#print axioms shift_b_period
end Q484.Height



