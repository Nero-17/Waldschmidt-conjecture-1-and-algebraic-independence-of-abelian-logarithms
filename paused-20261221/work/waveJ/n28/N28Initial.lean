import Mathlib

namespace Q484.N28

variable {K : Type*} [CommRing K]

theorem legendreInitial_det_constantCoeff
    (M : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (e : K)
    (h00 : PowerSeries.constantCoeff (M 0 0) = 1)
    (h01 : PowerSeries.constantCoeff (M 0 1) = 0)
    (h10 : PowerSeries.constantCoeff (M 1 0) = e)
    (h11 : PowerSeries.constantCoeff (M 1 1) = 1) :
    PowerSeries.constantCoeff M.det = 1 := by
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, h00, h11, h01, h10]
  simp

theorem legendreInitial_det_ne_zero [Nontrivial K]
    (M : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (e : K)
    (h00 : PowerSeries.constantCoeff (M 0 0) = 1)
    (h01 : PowerSeries.constantCoeff (M 0 1) = 0)
    (h10 : PowerSeries.constantCoeff (M 1 0) = e)
    (h11 : PowerSeries.constantCoeff (M 1 1) = 1) :
    M.det ≠ 0 := by
  intro hd
  have hc := legendreInitial_det_constantCoeff M e h00 h01 h10 h11
  rw [hd, map_zero] at hc
  exact zero_ne_one hc

end Q484.N28
