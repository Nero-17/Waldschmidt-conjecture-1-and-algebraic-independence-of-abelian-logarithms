import Q484.CrystalFull.JetSlice

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ F : Type*} [CommRing F]

theorem jetSlice_pderiv_some (f : MvPowerSeries (Option σ) F) (j : σ) :
    jetSlice (pderiv (some j) f) = pderiv j (jetSlice f) := by
  classical
  ext d n
  have he : (d + Finsupp.single j 1).optionElim n =
      d.optionElim n + Finsupp.single (some j) 1 := by
    rw [jetSlice_index, jetSlice_index, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      add_right_comm]
  rw [jetSlice_coeff_option, coeff_pderiv, coeff_pderiv, ← Nat.cast_succ,
    ← Nat.cast_succ, mul_comm (coeff (d + Finsupp.single j 1) (jetSlice f))]
  simp only [← nsmul_eq_mul, map_nsmul, jetSlice_coeff_option, he]
  simp [nsmul_eq_mul, mul_comm]

@[simp] theorem jetSlice_constantCoeff (f : MvPowerSeries (Option σ) F) :
    constantCoeff (jetSlice f) = jetZeroRestriction f := by
  apply PowerSeries.ext
  intro n
  rw [← coeff_zero_eq_constantCoeff_apply, jetSlice_coeff, jetZeroRestriction_coeff]
  simp

end Q484.CrystalFull
