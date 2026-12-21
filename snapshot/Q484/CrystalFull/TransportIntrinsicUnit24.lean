import Q484.CrystalFull.TransportLineCrystal

namespace Q484.CrystalFull

theorem transportIntrinsicUnit24 {K : Type*} [Field K] {T : Matrix (Fin 2) (Fin 2) K}
    (h : (T⁻¹).det = 1) : T.det = 1 ∧ IsUnit T := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_eq_one] at h
  exact ⟨h, (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [h]; exact isUnit_one)⟩

#print axioms transportIntrinsicUnit24
end Q484.CrystalFull
