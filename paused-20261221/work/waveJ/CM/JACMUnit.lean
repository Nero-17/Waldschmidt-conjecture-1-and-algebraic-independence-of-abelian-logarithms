import Mathlib

namespace Q484.JointCrystal
open PowerSeries

variable {K : Type*} [Field K]

-- Lines 1947, 1954–1958. S and T are the two series after removing q.
theorem cmHpScalar_unit (S T : PowerSeries K)
    (hs : constantCoeff S = 1) (ht : constantCoeff T = 1) :
    ∃ u : (PowerSeries K)ˣ,
      constantCoeff (u : PowerSeries K) = 1 ∧
      constantCoeff (↑(u⁻¹) : PowerSeries K) = 1 ∧
      (X * T) * (u : PowerSeries K) = X * S ∧
      (X * S) * (↑(u⁻¹) : PowerSeries K) = X * T ∧
      ∀ v : PowerSeries K, (X * T) * v = X * S → v = ↑u := by
  have hS : IsUnit S := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hs]; exact isUnit_one)
  have hT : IsUnit T := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [ht]; exact isUnit_one)
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨t, rfl⟩ := hT
  have hi (w : (PowerSeries K)ˣ) (hw : constantCoeff (↑w : PowerSeries K) = 1) :
      constantCoeff (↑(w⁻¹) : PowerSeries K) = 1 := by
    have hwInv : (↑w : PowerSeries K) * (↑(w⁻¹) : PowerSeries K) = 1 := w.val_inv
    have h := congrArg (constantCoeff : PowerSeries K →+* K) hwInv
    simpa only [map_mul, hw, one_mul, map_one] using h
  have cancel (a b : (PowerSeries K)ˣ) :
      (X * (b : PowerSeries K)) * (↑(a * b⁻¹) : PowerSeries K) = X * (↑a : PowerSeries K) := by
    have hbInv : (↑b : PowerSeries K) * (↑(b⁻¹) : PowerSeries K) = 1 := b.val_inv
    rw [Units.val_mul, mul_assoc, mul_left_comm (↑b : PowerSeries K), hbInv, mul_one]
  refine ⟨s * t⁻¹, ?_, ?_, cancel s t, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, hs, hi t ht, one_mul]
  · rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, ht, hi s hs, one_mul]
  · rw [mul_inv_rev, inv_inv]
    exact cancel t s
  · intro v hv
    exact mul_left_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero t.ne_zero)
      (hv.trans (cancel s t).symm)

end Q484.JointCrystal

