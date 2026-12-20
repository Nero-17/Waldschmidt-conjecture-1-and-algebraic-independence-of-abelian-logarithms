import Q484.Katz.Entry77PureCutBound
namespace Q484.Katz
open Q484.JointCrystal Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {I J K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
set_option maxHeartbeats 1500000

theorem entry77PureCut_price (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    [Fintype (Col I J)] [DecidableEq (Col I J)] :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ P M : ℝ, 0 ≤ P → 0 ≤ M →
    ∀ C : Matrix (Fin 2) (Fin 2) K,
    (∀ i j, ‖B⁻¹ i j - C i j‖ ≤ (2:ℝ)^(-40*P-(M+b))) →
    ∀ {N : ℕ} (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex I J → K) (c d : Cross I J K) (a : Node I J N),
    aeval (markedEntries mp B) p = 0 →
    ∀ w, ‖receivingJet p mp B c d a w -
      pureCoordinates (2 * degreeBound p) (entry77PureCut I J B C) w‖ ≤ (2:ℝ)^(-40*P-M) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖fun i j => B i j‖ (show (1:ℝ) < 2 by norm_num)
  refine ⟨(n:ℝ),Nat.cast_nonneg _,?_⟩
  intro P M hP hM C cut N p mp c d a hp w
  have h : ‖fun i j => B i j‖ * (2:ℝ)^(-40*P-(M+(n:ℝ))) ≤ (2:ℝ)^(-40*P-M) := by
    rw [← Real.rpow_natCast] at hn
    refine (mul_le_mul_of_nonneg_right hn.le (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) (by ring))
  have small : (2:ℝ)^(-40*P-M) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  exact (entry77PureCut_bound p mp B C c d a hb hp _ cut (h.trans small) w).trans h

#print axioms entry77PureCut_price
end Q484.Katz
