import Q484.JointCrystal.Entry75IntegralDisc

namespace Q484.JointCrystal
variable {F : Type*} [Field F] [CharZero F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F

theorem entry75QuadCoeffs (A : M₂) (t : ℤ) (d : ℕ)
    (ns : ∀ c : F, A ≠ c • (1 : M₂))
    (quad : A^2 - (t:F) • A + (d:F) • (1 : M₂) = 0) :
    A.trace = (t:F) ∧ A.det = (d:F) := by
  have ch : A^2 - A.trace • A + A.det • (1 : M₂) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.one_apply] <;> ring
  have he : (A.trace - (t:F)) • A = (A.det - (d:F)) • (1 : M₂) := by
    rw [sub_smul, sub_smul]
    exact sub_eq_zero.mp (by rw [← sub_self (0 : M₂)]; conv_rhs => lhs; rw [← quad]
                             conv_rhs => rhs; rw [← ch]
                             abel)
  have ht : A.trace = (t:F) := by
    by_contra h
    apply ns ((A.trace - (t:F))⁻¹ * (A.det - (d:F)))
    rw [mul_smul, ← he, inv_smul_smul₀ (sub_ne_zero.mpr h)]
  rw [ht, sub_self, zero_smul] at he
  exact ⟨ht, sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right one_ne_zero)⟩

theorem entry75IntNonScalar (A : M₂) (a : ℤ) (b : ℕ)
    (ht : A.trace = (a:F)) (hd : A.det = (b:F))
    (hn : ∀ n : ℤ, (A - (n : M₂)).det ≠ 0) :
    ∀ c : F, A ≠ c • (1 : M₂) := by
  have sep := entry75IntegralDisc (K:=F) A a b ht hd hn
  rintro c rfl
  apply sep
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.one_apply]
  ring

#print axioms entry75QuadCoeffs
#print axioms entry75IntNonScalar
theorem entry75IntegerNonScalar (A : M₂) (a b : ℤ)
    (ht : A.trace = (a:F)) (hd : A.det = (b:F))
    (hn : ∀ n : ℤ, (A - (n : M₂)).det ≠ 0) :
    ∀ c : F, A ≠ c • (1 : M₂) := by
  intro c he
  have eq : (a:F)^2 = 4 * (b:F) := by
    rw [← ht, ← hd, he]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.one_apply]
    ring
  have h : a^2 = 4*b := by exact_mod_cast eq
  have hb : 0 ≤ b := by nlinarith [sq_nonneg a]
  have hd' : A.det = (b.toNat : F) := by
    rw [hd]
    exact_mod_cast (Int.toNat_of_nonneg hb).symm
  exact entry75IntNonScalar A a b.toNat ht hd' hn c he

#print axioms entry75IntegerNonScalar
end Q484.JointCrystal

