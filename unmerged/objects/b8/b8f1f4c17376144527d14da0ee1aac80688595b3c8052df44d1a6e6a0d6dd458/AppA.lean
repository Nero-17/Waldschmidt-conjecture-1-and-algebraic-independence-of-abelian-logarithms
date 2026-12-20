import Q484.Stopping.ColumnBasis
import Q484.Stopping.Minor
import Q484.Tensor.SepTail

namespace Q484.Tensor

open Q484.Stopping

variable {κ : Type} [Fintype κ] {n : ℕ}

theorem sep_minor_form (a : Fin n → κ → ℤ) (X : κ → ℤ)
    (h : LinearIndependent ℂ (fun i => integralForm ℂ (Fin.cons (α := fun _ => κ → ℤ) X a i)))
    (B : ℕ) (ha : ∀ i j, (a i j).natAbs ≤ B) :
    ∃ F : (κ → ℤ) →ₗ[ℤ] ℤ, F X ≠ 0 ∧ (∀ i, F (a i) = 0) ∧
      ∀ Y, (∀ j, |Y j| ≤ 1) → |F Y| ≤ ((n+1)*n.factorial*B^n : ℕ) := by
  obtain ⟨e,he⟩ := integralForm_column_basis (Fin.cons (α := fun _ => κ → ℤ) X a) h
  let M := fun Y : κ → ℤ => Matrix.of fun i j : Fin (n+1) => Fin.cons (α := fun _ => κ → ℤ) Y a i (e j)
  let c := fun j : Fin (n+1) => (-1 : ℤ)^j.val *
    (Matrix.of fun i k : Fin n => a i (e (j.succAbove k))).det
  let F : (κ → ℤ) →ₗ[ℤ] ℤ := {
    toFun := fun Y => ∑ j, c j * Y (e j)
    map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have eq (Y) : F Y = (M Y).det := by
    change (∑ j, c j * Y (e j)) = _
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    unfold c
    rw [mul_right_comm]
    rfl
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [eq]
    intro hz
    apply he
    change ((Int.castRingHom ℂ).mapMatrix (M X)).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  · intro i
    rw [eq]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
    ext j
    simp [M]
  · intro Y hY
    change |∑ j, c j * Y (e j)| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (n+1), ((n.factorial * B^n : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) (hY _)).trans
        simp only [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        rw [← Int.natCast_natAbs]
        exact_mod_cast stopping_minor_size _ B (fun i k => ha i (e (j.succAbove k)))
      _ = _ := by simp [mul_assoc]

#check Real.exists_rat_abs_sub_lt_and_den_le
#check Real.infinite_rat_abs_sub_lt_one_div_den_sq
#check Matrix.det_zero_of_row_eq
#check Int.isCoprime_iff_gcd_eq_one
#check Rat.reduced
#check Rat.isCoprime_num_den
end Q484.Tensor
