import Mathlib.RingTheory.MvPowerSeries.Derivative

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ F : Type*} [CommSemiring F]

theorem jetPartialCommute (i j : σ) (f : MvPowerSeries σ F) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  ext d
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
  rw [add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1), mul_right_comm]

theorem jetPartialNat (i : σ) (n : ℕ) :
    pderiv i (n : MvPowerSeries σ F) = 0 := by
  rw [← map_natCast (C : F →+* MvPowerSeries σ F), pderiv_C]

theorem jetPartialC (i : σ) (a : F) :
    pderiv i (C a : MvPowerSeries σ F) = 0 := pderiv_C

end Q484.CrystalFull

