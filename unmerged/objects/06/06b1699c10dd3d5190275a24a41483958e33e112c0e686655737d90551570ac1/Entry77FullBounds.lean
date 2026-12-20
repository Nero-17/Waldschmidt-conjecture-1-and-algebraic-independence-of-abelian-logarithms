import Q484.Katz.Entry77LiftReceiving
import Q484.HeightGrid.ArchNodes

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial

theorem entry77RatBounds {V W : Type} [Finite W] (P : W → MvPolynomial V ℚ) :
    ∃ (d : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ (F : Type) [Field F] [NumberField F]
      (τ : F →ₐ[ℚ] ℂ) (w : W),
      (MvPolynomial.map (algebraMap ℚ F) (P w)).totalDegree ≤ d ∧
      nodeMass τ 1 (MvPolynomial.map (algebraMap ℚ F) (P w)) ≤ M := by
  classical
  obtain ⟨d, hd⟩ := (Set.finite_range (fun w => (P w).totalDegree)).bddAbove
  obtain ⟨M, hM⟩ := (Set.finite_range (fun w =>
    ∑ j ∈ (P w).support, ‖algebraMap ℚ ℂ ((P w).coeff j)‖)).bddAbove
  refine ⟨d, max 1 M, le_max_left _ _, ?_⟩
  intro F _ _ τ w
  refine ⟨(show (MvPolynomial.map (algebraMap ℚ F) (P w)).totalDegree ≤ (P w).totalDegree from
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (hd ⟨w,rfl⟩), ?_⟩
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (hM ⟨w,rfl⟩)
  unfold nodeMass
  simp only [MvPolynomial.coeff_map, τ.commutes, Nat.cast_one, one_pow,
    Finset.prod_const_one, mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_map_subset _ _)
    (fun _ _ _ => norm_nonneg _)

theorem entry77FullBounds {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {n : ℕ} (y : Node I J n) :
    ∃ (d : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ (F : Type) [Field F] [NumberField F]
      (τ : F →ₐ[ℚ] ℂ) (w : Fin (2 * degreeBound q) → Col I J),
      (MvPolynomial.map (algebraMap ℚ F) (entry77FullPoly entry77Idx q
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)).totalDegree ≤ d ∧
      nodeMass τ 1 (MvPolynomial.map (algebraMap ℚ F) (entry77FullPoly entry77Idx q
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)) ≤ M :=
  entry77RatBounds (fun w : Fin (2 * degreeBound q) → Col I J =>
    entry77FullPoly entry77Idx q (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)

#print axioms entry77FullBounds
end Q484.Katz
