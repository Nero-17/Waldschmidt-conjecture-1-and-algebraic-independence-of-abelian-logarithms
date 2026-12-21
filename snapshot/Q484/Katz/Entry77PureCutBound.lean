import Q484.Katz.Entry77PureCut
namespace Q484.Katz
open Q484.JointCrystal Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {I J K : Type} [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000

theorem entry77CutMatrix (B C : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (δ : ℝ) (cut : ∀ i j, ‖B⁻¹ i j - C i j‖ ≤ δ) (i j : Fin 2) :
    ‖(1 : Matrix (Fin 2) (Fin 2) K) i j - (C * B) i j‖ ≤ ‖fun a b => B a b‖ * δ := by
  have inv := Matrix.nonsing_inv_mul B (show IsUnit B.det by rw [hb]; exact isUnit_one)
  have h (r : Fin 2) : ‖(B⁻¹ i r - C i r) * B r j‖ ≤ ‖fun a b => B a b‖ * δ := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul ((norm_le_pi_norm (fun t => B r t) j).trans
      (norm_le_pi_norm (fun a b => B a b) r)) (cut i r) (norm_nonneg _) (norm_nonneg _)
  rw [← inv,← Matrix.sub_apply,← Matrix.sub_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h 0) (h 1))

private theorem prodError {n : ℕ} (x y : Fin n → K) (ε : ℝ) (he : 0 ≤ ε) (small : ε ≤ 1)
    (hx : ∀ i, ‖x i‖ ≤ 1) (h : ∀ i, ‖x i - y i‖ ≤ ε) (s : Finset (Fin n)) :
    ‖∏ i ∈ s, x i‖ ≤ 1 ∧ ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simp [he]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have hy := IsUltrametricDist.norm_add_le_max (x i) (y i - x i)
    rw [add_sub_cancel,norm_sub_rev] at hy
    have bound := hy.trans (max_le (hx i) ((h i).trans small))
    constructor
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih.1).trans (hx i)
    rw [show x i * (∏ j ∈ s, x j) - y i * (∏ j ∈ s, y j) =
      (x i - y i) * (∏ j ∈ s, x j) + y i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih.1).trans (h i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) bound).trans ih.2

theorem entry77PureCut_bound [CharZero K] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {N : ℕ} (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex I J → K) (B C : Matrix (Fin 2) (Fin 2) K)
    (c d : Cross I J K) (a : Node I J N) (hb : B.det = 1)
    (hp : aeval (markedEntries mp B) p = 0)
    (δ : ℝ) (cut : ∀ i j, ‖B⁻¹ i j - C i j‖ ≤ δ)
    (small : ‖fun a b => B a b‖ * δ ≤ 1) (w : Fin (2 * degreeBound p) → Col I J) :
    ‖receivingJet p mp B c d a w -
      pureCoordinates (2 * degreeBound p) (entry77PureCut I J B C) w‖ ≤ ‖fun a b => B a b‖ * δ := by
  have hd := (norm_nonneg _).trans (cut 0 0)
  have he := mul_nonneg (norm_nonneg (fun a b => B a b)) hd
  rw [receiving_at_zero p mp B c d a hb hp]
  refine (prodError (fun i => Q484.JointCrystal.jetDirection I J K (w i))
    (fun i => entry77PureCut I J B C (w i)) _ he small ?_ ?_ Finset.univ).2
  · intro i
    cases w i <;> simp [Q484.JointCrystal.jetDirection,Matrix.one_apply] <;> split <;> simp
  · intro i
    cases w i <;> first | exact entry77CutMatrix B C hb δ cut _ _ | simp [entry77PureCut,he]

#print axioms entry77PureCut_bound
end Q484.Katz
