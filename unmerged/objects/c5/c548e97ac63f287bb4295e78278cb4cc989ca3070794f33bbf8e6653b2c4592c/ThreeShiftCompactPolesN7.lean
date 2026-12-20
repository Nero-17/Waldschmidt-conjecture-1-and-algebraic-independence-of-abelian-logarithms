import Q484.MixedSlots.ThreeGridPoleN6
import Q484.MixedSlots.ThreeShiftPowerPolesN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal Filter
open scoped PeriodPair Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 340000
theorem threeShiftCompactPole1N7 (L : PeriodPair) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ L.lattice, ε ≤ ‖z-p‖) → ‖tracePeriodZeta L z‖ ≤ C / ε^1 := by
  exact chart_power_polesN7 1 K (L.lattice : Set ℂ) hK (tracePeriodZeta L)
    (fun p _ hp => (trace_period_zeta_deriv L p hp).continuousAt) (by
      intro p _ hp
      obtain ⟨f,hf,h⟩ := threeGridPoleN6 L ⟨p,hp⟩
      change ∀ᶠ z in 𝓝 p, z ≠ p → tracePeriodZeta L z = (z - p)⁻¹ + f z ∧ ℘[L] z = 1 / (z - p)^2 - deriv f z ∧ ℘'[L] z = -2 / (z - p)^3 - deriv (deriv f) z at h
      refine ⟨fun z => 1 + (z-p)*f z,continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul hf.continuousAt),?_⟩
      filter_upwards [h] with z hz
      intro hn
      rw [(hz hn).1,pow_one,mul_add,mul_inv_cancel₀ (sub_ne_zero.mpr hn)])

#print axioms threeShiftCompactPole1N7
private theorem compactPrincipalN7 (K D : Set ℂ) (hK : IsCompact K)
    (F : ℂ → ℂ) (n : ℕ) (a : ℂ)
    (reg : ∀ p ∉ D, ContinuousAt F p)
    (principal : ∀ p ∈ D, ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → F z = a / (z-p)^n - g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ D, ε ≤ ‖z-p‖) → ‖F z‖ ≤ C / ε^n := by
  apply chart_power_polesN7 n K D hK F (fun p _ hp => reg p hp)
  intro p _ hp
  obtain ⟨g,hg,h⟩ := principal p hp
  refine ⟨fun z => a - (z-p)^n*g z, continuousAt_const.sub
    (((continuousAt_id.sub continuousAt_const).pow n).mul hg),?_⟩
  filter_upwards [h] with z hz
  intro hn
  rw [hz hn,mul_sub,mul_comm ((z-p)^n),div_mul_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr hn))]

private theorem poleXRegN7 (L : PeriodPair) (p : ℂ) (hp : p ∉ L.lattice) :
    ContinuousAt ℘[L] p :=
  (L.analyticOnNhd_weierstrassP p hp).continuousAt

private theorem poleYRegN7 (L : PeriodPair) (p : ℂ) (hp : p ∉ L.lattice) :
    ContinuousAt ℘'[L] p :=
  (trace_period_dy L p hp).continuousAt

theorem threeShiftCompactPole2N7 (L : PeriodPair) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ L.lattice, ε ≤ ‖z-p‖) → ‖℘[L] z‖ ≤ C / ε^2 := by
  refine compactPrincipalN7 K (L.lattice : Set ℂ) hK ℘[L] 2 1 (poleXRegN7 L) ?_
  intro p hp
  obtain ⟨f,hf,h⟩ := threeGridPoleN6 L ⟨p,hp⟩
  exact ⟨deriv f,hf.deriv.continuousAt,h.mono fun z hz hn => (hz hn).2.1⟩

#print axioms threeShiftCompactPole2N7
theorem threeShiftCompactPole3N7 (L : PeriodPair) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ L.lattice, ε ≤ ‖z-p‖) → ‖℘'[L] z‖ ≤ C / ε^3 := by
  refine compactPrincipalN7 K (L.lattice : Set ℂ) hK ℘'[L] 3 (-2) (poleYRegN7 L) ?_
  intro p hp
  obtain ⟨f,hf,h⟩ := threeGridPoleN6 L ⟨p,hp⟩
  exact ⟨deriv (deriv f),hf.deriv.deriv.continuousAt,h.mono fun z hz hn => (hz hn).2.2⟩

#print axioms threeShiftCompactPole3N7
end Q484.MixedSlots
