import Mathlib

namespace Q484.JointCrystal
open Polynomial
variable {F : Type*} [Field F] [CharZero F]
local notation "M₂" => Matrix (Fin 2) (Fin 2)

theorem entry75Betti (σ : F →+* ℂ) (A : M₂ F) (B : M₂ ℂ) (X₀ : M₂ ℚ)
    (hb : B.det ≠ 0)
    (inter : B * (algebraMap ℚ ℂ).mapMatrix X₀ = σ.mapMatrix A * B)
    (t : ℤ) (d : ℕ) (quad : A ^ 2 - (t : M₂ F) * A + (d : M₂ F) = 0)
    (hn : ∀ n : ℤ, (A - (n : M₂ F)).det ≠ 0) :
    ∀ c : F, A ≠ c • (1 : M₂ F) := by
  intro c eq
  have scalar : σ.mapMatrix A = σ c • (1 : M₂ ℂ) := by
    rw [eq]
    ext i j
    simp [Matrix.one_apply, apply_ite σ]
  rw [scalar, smul_mul_assoc, one_mul] at inter
  have hh := congrArg (fun U : M₂ ℂ => B⁻¹ * U) inter
  change B⁻¹ * (B * _) = B⁻¹ * (σ c • B) at hh
  rw [← mul_assoc, mul_smul_comm, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb),
    one_mul] at hh
  have hq := congrArg (fun U : M₂ ℂ => U 0 0) hh
  let q := X₀ 0 0
  have rat : (q : F) = c := by
    apply σ.injective
    rw [map_ratCast]
    simpa [q] using hq
  have qc : c^2 - (t:F)*c + (d:F) = 0 := by
    rw [eq, pow_two, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at quad
    have z := congrArg (fun U : M₂ F => U 0 0) quad
    rw [← zsmul_one t, ← Int.cast_smul_eq_zsmul F t,
      ← nsmul_one d, ← Nat.cast_smul_eq_nsmul F d] at z
    simpa [pow_two,mul_comm] using z
  have qr : q^2 - (t:ℚ)*q + (d:ℚ) = 0 := by
    apply (algebraMap ℚ F).injective
    simp [rat, qc]
  have hi : IsIntegral ℤ q := by
    refine ⟨X^2 + (C (-t) * X + C (d : ℤ)),
      monic_X_pow_add degree_linear_lt, ?_⟩
    simp
    linear_combination qr
  obtain ⟨n, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have cn : c = (n:F) := by rw [← rat, ← he]; simp
  apply hn n
  rw [eq, cn, Int.cast_smul_eq_zsmul, zsmul_one, sub_self, Matrix.det_zero]

#print axioms entry75Betti
end Q484.JointCrystal
