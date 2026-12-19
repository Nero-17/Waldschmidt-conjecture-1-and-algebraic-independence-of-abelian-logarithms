import Q484.Katz.Entry77PureCutBound
namespace Q484.Katz
open Q484.JointCrystal Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {I J K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
set_option maxHeartbeats 1500000

private theorem prodPriceError {n : ℕ} (x y : Fin n → K) (ε : ℝ) (he : 0 ≤ ε) (small : ε ≤ 1)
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

theorem entry77PureCut_price (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ P M : ℝ, 0 ≤ P → 0 ≤ M →
    ∀ C : Matrix (Fin 2) (Fin 2) K,
    (∀ i j, ‖B⁻¹ i j - C i j‖ ≤ (2:ℝ)^(-40*P-(M+b))) →
    ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
    ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
      pureCoordinates k (entry77PureCut I J B C) w‖ ≤ (2:ℝ)^(-40*P-M) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖fun i j => B i j‖ (show (1:ℝ) < 2 by norm_num)
  refine ⟨(n:ℝ),Nat.cast_nonneg _,?_⟩
  intro P M hP hM C cut I J k w
  have h : ‖fun i j => B i j‖ * (2:ℝ)^(-40*P-(M+(n:ℝ))) ≤ (2:ℝ)^(-40*P-M) := by
    rw [← Real.rpow_natCast] at hn
    refine (mul_le_mul_of_nonneg_right hn.le (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) (by ring))
  have small : (2:ℝ)^(-40*P-M) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have he := mul_nonneg (norm_nonneg (fun a b => B a b)) (show 0 ≤ (2:ℝ)^(-40*P-(M+(n:ℝ))) by positivity)
  apply le_trans _ h
  refine (prodPriceError (fun i => Q484.JointCrystal.jetDirection I J K (w i))
    (fun i => entry77PureCut I J B C (w i)) _ he (h.trans small) ?_ ?_ Finset.univ).2
  · intro i
    cases w i <;> simp [Q484.JointCrystal.jetDirection,Matrix.one_apply] <;> split <;> simp
  · intro i
    cases w i <;> first | exact entry77CutMatrix B C hb _ cut _ _ | (simp only [entry77PureCut,Q484.JointCrystal.jetDirection,sub_self,norm_zero]; exact he)

#print axioms entry77PureCut_price
end Q484.Katz
