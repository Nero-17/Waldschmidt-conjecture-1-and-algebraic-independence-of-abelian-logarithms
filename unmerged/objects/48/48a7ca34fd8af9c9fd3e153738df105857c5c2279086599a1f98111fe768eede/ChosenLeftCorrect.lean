import Q484.General.DiscardRank
import Q484.HeightComplex.ModeRows
namespace Q484.Height
open Q484.General Q484.Tensor Q484.Local
variable {I A B F : Type} [Field F] [Fintype I] [DecidableEq I]

theorem chosenLeftCorrect (τ : F →+* ℂ) (raw : A → B → Matrix I I F)
    (U : Matrix I I F) (ideal : A → B → Matrix I I ℂ) {deleted : ℕ} {ε : ℝ}
    (hleft : ∀ r w, ∃ D E : Matrix I I ℂ,
      (raw r w).map τ = ideal r w + D + E ∧ D.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∀ r w, ∃ D E : Matrix I I ℂ,
      (raw r w * U).map τ = ideal r w + D + E ∧
      D.rank ≤ deleted + (1-U).rank ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro r w
  obtain ⟨D,E,he,hd,hE⟩ := hleft r w
  refine ⟨D + ((raw r w * U).map τ - (raw r w).map τ), E, ?_, ?_, hE⟩
  · rw [he]
    abel
  · refine (rankSumBound _ _).trans (Nat.add_le_add hd ((mapped_difference_rank τ _ _).trans ?_))
    rw [show raw r w * U - raw r w = (-raw r w) * (1-U) by rw [mul_sub,mul_one,neg_mul]; abel]
    exact Matrix.rank_mul_le_right _ _

theorem chosenLeftCost (U : Matrix I I F) {deleted c : ℕ} {R C : ℝ} (hR : 1 ≤ R)
    (hd : (deleted:ℝ) ≤ C*(R^30)⁻¹*Fintype.card I)
    (hu : ((1-U).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(c:ℝ))) :
    ((deleted+(1-U).rank:ℕ):ℝ) ≤ (C+2*(c:ℝ))*(R^30)⁻¹*Fintype.card I := by
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 30 ≤ 31))
    (Nat.cast_nonneg (1-U).rank)).trans hu
  rw [Nat.cast_add,add_mul,add_mul]
  refine add_le_add hd ?_
  rw [mul_right_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm (2*(c:ℝ))]; exact hb)

#print axioms chosenLeftCorrect
#print axioms chosenLeftCost
end Q484.Height
