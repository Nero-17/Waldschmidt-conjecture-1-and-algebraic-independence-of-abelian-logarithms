import Q484.CrystalFull.TransportLineCrystal

namespace Q484.CrystalFull

theorem transportIntrinsicUnit24 {K : Type*} [Field K] {T : Matrix (Fin 2) (Fin 2) K}
    (h : (T⁻¹).det = 1) : T.det = 1 ∧ IsUnit T := by
  rw [Matrix.det_nonsing_inv] at h
  have d : T.det = 1 := by simpa using congrArg (fun x : K => x⁻¹) h
  exact ⟨d, (Matrix.isUnit_iff_isUnit_det _).mpr (d.symm ▸ isUnit_one : IsUnit T.det)⟩

#print axioms transportIntrinsicUnit24
end Q484.CrystalFull
