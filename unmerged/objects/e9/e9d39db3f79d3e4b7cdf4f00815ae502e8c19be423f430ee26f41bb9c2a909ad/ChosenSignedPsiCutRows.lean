import Q484.JointCrystal.ManyArithmeticFinalSlot
import Q484.HeightComplex.GridNodeMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal MvPolynomial
open scoped Classical
variable {F X V I J S U T : Type} [Field F] [CharZero F] [Fintype X]

theorem signed_rename_row_sum (σ : F →ₐ[ℚ] ℂ) (s : Finset T)
    (p : T → Matrix X X (MvPolynomial (FinalParam I J S) F)) (i : X) :
    ∑ j, nodeMass σ 1 (rename signedSlot ((∑ a ∈ s, p a) i j)) ≤
      ∑ a ∈ s, ∑ j, nodeMass σ 1 (rename signedSlot (p a i j)) := by
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sum_apply, map_sum, gridNodeSimplex]
  exact simplexMass_sum _ _

set_option maxHeartbeats 1400000 in
theorem signed_psi_cut_rows (σ : F →ₐ[ℚ] ℂ) (cut : ℕ)
    (terms : U → ℕ → Finset T) (q : U → ℕ → T → MvPolynomial V F)
    (P : U → ℕ → T → (V →₀ ℕ) → Matrix X X (MvPolynomial (FinalParam I J S) F))
    {A B : ℝ}
    (hp : ∀ u h, h ∈ Finset.range (cut+1) → ∀ t ∈ terms u h, ∀ m ∈ (q u h t).support,
      ∀ i, ∑ j, nodeMass σ 1 (rename signedSlot (P u h t m i j)) ≤ (2:ℝ)^A)
    (hc : ∀ u, (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h,
      ((q u h t).support.card : ℝ)) ≤ (2:ℝ)^B) (u : U) (i : X) :
    ∑ j, nodeMass σ 1 (rename signedSlot
      ((∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support, P u h t m) i j))
      ≤ (2:ℝ)^(A+B) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc u) (by positivity))
  rw [Finset.sum_mul]
  refine (signed_rename_row_sum σ _ _ i).trans (Finset.sum_le_sum fun h hh => ?_)
  rw [Finset.sum_mul]
  refine (signed_rename_row_sum σ _ _ i).trans (Finset.sum_le_sum fun t ht => ?_)
  refine (signed_rename_row_sum σ _ _ i).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum fun m hm => hp u h hh t ht m hm i)

#print axioms signed_psi_cut_rows
end Q484.Signed.Direct
