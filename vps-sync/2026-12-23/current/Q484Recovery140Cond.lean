import Mathlib
namespace Q484.HeightDisk
open PowerSeries Finset
theorem recovery140_hp_factor {K : Type*} [Field K] (S E : PowerSeries K)
    (hs : constantCoeff S = 1) (he : constantCoeff E = 1) :
    IsUnit (S * E) ∧ S * E * (S * E)⁻¹ = 1 ∧
    constantCoeff ((S * E)⁻¹) = 1 ∧
    ∀ n : ℕ, coeff (n+1) ((S * E)⁻¹) =
      -(∑ x ∈ antidiagonal (n+1),
        if x.2 < n+1 then coeff x.1 (S * E) * coeff x.2 ((S * E)⁻¹) else 0) := by
  have h : constantCoeff (S * E) = 1 := by rw [map_mul,hs,he,one_mul]
  have hm := PowerSeries.mul_inv_cancel (S * E) (by rw [h]; exact one_ne_zero)
  refine ⟨⟨⟨S * E, (S * E)⁻¹, hm, (mul_comm _ _).trans hm⟩, rfl⟩,hm,?_,?_⟩
  · rw [PowerSeries.constantCoeff_inv,h,inv_one]
  · intro n
    rw [PowerSeries.coeff_inv,if_neg (Nat.succ_ne_zero n),h,inv_one,neg_one_mul]

theorem recovery140_cancel {K : Type*} [Field K] (S E Y : PowerSeries K)
    (hs : constantCoeff S = 1) (he : constantCoeff E = 1) :
    Y * (S * E) * (S * E)⁻¹ = Y := by
  rw [mul_assoc,(recovery140_hp_factor S E hs he).2.1,mul_one]
end Q484.HeightDisk
