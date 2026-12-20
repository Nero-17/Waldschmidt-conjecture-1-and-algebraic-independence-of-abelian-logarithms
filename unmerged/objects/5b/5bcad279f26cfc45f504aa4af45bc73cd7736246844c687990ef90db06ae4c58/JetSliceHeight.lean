import Q484.CrystalFull.JetMixed
import Q484.CrystalFull.JetULift

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ F L K : Type*} [CommRing F] [CommRing L] [NormedField K]

theorem map_jetULift (φ : F →+* L) (v : PowerSeries F) :
    MvPowerSeries.map φ (jetULift (σ := σ) v) = jetULift (PowerSeries.map φ v) := by
  classical
  ext d
  rw [MvPowerSeries.coeff_map]
  by_cases h : ∀ j, d (some j) = 0
  · have he : d = Finsupp.single none (d none) := by
      ext i
      cases i <;> simp [h]
    rw [he, jetULift_coeff, jetULift_coeff, PowerSeries.coeff_map]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    rw [jetULift_coeff_zero v d j hj, jetULift_coeff_zero _ d j hj, map_zero]

theorem jetZeroRestriction_map (φ : F →+* L) (f : MvPowerSeries (Option σ) F) :
    jetZeroRestriction (MvPowerSeries.map φ f) = PowerSeries.map φ (jetZeroRestriction f) := by
  apply PowerSeries.ext
  intro n
  rw [jetZeroRestriction_coeff, MvPowerSeries.coeff_map, PowerSeries.coeff_map,
    jetZeroRestriction_coeff]

variable {ρ δ M : ℝ}

theorem jetULift_bound (hr : 0 < ρ) (hd : 0 < δ) (v : PowerSeries K)
    (hv : ∀ n, ‖PowerSeries.coeff n v‖ * ρ^n ≤ M) :
    (mixedJetRadius ρ δ hr hd).Bound (jetULift (σ := σ) v) M := by
  classical
  intro d
  by_cases h : ∀ j, d (some j) = 0
  · have he : d = Finsupp.single none (d none) := by
      ext i
      cases i <;> simp [h]
    have hw : (mixedJetRadius ρ δ hr hd).weight (Finsupp.single (none : Option σ) (d none)) =
        ρ^(d none) := by
      simpa using mixedJetWeight (σ := σ) hr hd 0 rfl (d none)
    rw [he, jetULift_coeff, hw]
    exact hv _
  · push Not at h
    obtain ⟨j,hj⟩ := h
    rw [jetULift_coeff_zero v d j hj, norm_zero, zero_mul]
    exact (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le 0)).trans (hv 0)

theorem jetULift_map_bound (φ : F →+* K) (hr : 0 < ρ) (hd : 0 < δ) (v : PowerSeries F)
    (hv : ∀ n, ‖φ (PowerSeries.coeff n v)‖ * ρ^n ≤ M) :
    (mixedJetRadius ρ δ hr hd).Bound (MvPowerSeries.map φ (jetULift (σ := σ) v)) M := by
  rw [map_jetULift]
  apply jetULift_bound hr hd
  intro n
  rw [PowerSeries.coeff_map]
  exact hv n

end Q484.CrystalFull
