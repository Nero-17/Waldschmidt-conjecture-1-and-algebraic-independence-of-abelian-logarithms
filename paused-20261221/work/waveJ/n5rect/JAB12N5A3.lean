import JV10RowsB1712
namespace Q484.Tensor
open scoped Classical

theorem pathEndpointLossAB {Letter : Type} (R s length : ℕ)
    (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Option (Fin (count i)) → List Letter)
    (hl : ∀ i j, (word i j).length ≤ length)
    (loss : ℝ) (hp : 0 ≤ loss)
    (error : ((i : Fin s) → Option (Fin (count i))) → ℂ)
    (he : ∀ a, ‖error a‖ ≤ (((∑ i, (word i (a i)).length) + 2 : ℕ) : ℝ) * loss) :
    (∀ a : (i : Fin s) → Option (Fin (count i)),
      (∑ i, (word i (a i)).length) + 2 ≤ s * length + 2) ∧
    ‖∑ a, error a‖ ≤ (((3 * R + 1)^s : ℕ) : ℝ) * (((s * length + 2 : ℕ) : ℝ) * loss) := by
  classical
  have hlen (a : (i : Fin s) → Option (Fin (count i))) :
      (∑ i, (word i (a i)).length) + 2 ≤ s * length + 2 := by
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _i : Fin s, length := Finset.sum_le_sum fun i _ => hl i (a i)
      _ = _ := by simp
  have hcard : Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _i : Fin s, (3 * R + 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro i _
        rw [Fintype.card_option,Fintype.card_fin]
        exact Nat.add_le_add_right (hc i) 1
      _ = _ := by simp
  refine ⟨hlen,?_⟩
  calc
    _ ≤ ∑ a, ‖error a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : (i : Fin s) → Option (Fin (count i)), (((s * length + 2 : ℕ) : ℝ) * loss) :=
      Finset.sum_le_sum fun a _ => (he a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen a)) hp)
    _ = (Fintype.card ((i : Fin s) → Option (Fin (count i))) : ℝ) *
        (((s * length + 2 : ℕ) : ℝ) * loss) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

theorem pathTwoErrorsAB {Letter : Type} (R s length : ℕ)
    (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Option (Fin (count i)) → List Letter)
    (hl : ∀ i j, (word i j).length ≤ length)
    (direction localization growth : ℝ) (hd : 0 ≤ direction) (hloc : 0 ≤ localization)
    (hg : 0 ≤ growth) (error : ((i : Fin s) → Option (Fin (count i))) → ℂ)
    (he : ∀ a, ‖error a‖ ≤ (((∑ i, (word i (a i)).length) + 2 : ℕ) : ℝ) *
      ((direction + localization) * growth)) :
    ‖∑ a, error a‖ ≤ (((3 * R + 1)^s : ℕ) : ℝ) *
      (((s * length + 2 : ℕ) : ℝ) * ((direction + localization) * growth)) :=
  (pathEndpointLossAB R s length count hc word hl ((direction + localization) * growth)
    (by positivity) error he).2
end Q484.Tensor
