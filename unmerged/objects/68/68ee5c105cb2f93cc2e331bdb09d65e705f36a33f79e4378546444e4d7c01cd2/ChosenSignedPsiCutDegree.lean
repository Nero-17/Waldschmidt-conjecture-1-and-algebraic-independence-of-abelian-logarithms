import Q484.SignedFull.DirectPsiPieceDegree
import Q484.HeightFull.ChosenSignedCorrectedDegree
import Q484.HeightFull.ChosenSignedSliceDegree
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Tensor MvPolynomial
variable {I J F S E A Z W T V : Type} [Fintype I] [Fintype J] [Field F] [Field E]
  [Fintype A] [DecidableEq A]

theorem chosen_signed_psi_cut_degree (σ : F →+* E)
    (terms : Z → ℕ → Finset T) (q : Z → ℕ → T → MvPolynomial (ChosenGenerator I J) F)
    (index : Z → ∀ h, T → Fin h → MarkParam I J) (c : I → F)
    (cut D extra w len : ℕ)
    (P : Z → ℕ → T → (ChosenGenerator I J →₀ ℕ) → Matrix A A (MvPolynomial (FinalParam I J S) F))
    (B₁ : Z → ℕ → T → (ChosenGenerator I J →₀ ℕ) → Matrix A A F)
    (hq : ∀ u h, h ≤ cut → ∀ t ∈ terms u h, (q u h t).totalDegree ≤ D)
    (hp : ∀ u h, h ≤ cut → ∀ t ∈ terms u h, ∀ m ∈ (q u h t).support, ∀ a b,
      (P u h t m a b).totalDegree ≤
        2*(directPsiPiece c (index u h t) (q u h t) m).totalDegree + extra)
    (right : Matrix A A F) (lift : Z → Matrix A A F)
    (words : W → List Z) (out : Matrix V A F) (input : Matrix A V F)
    (hlen : ∀ t, (words t).length ≤ len) (l : W × V) (j : V) :
    let Q := fun u => ∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms u h, ∑ m ∈ (q u h t).support,
      P u h t m * (B₁ u h t m).map (C : F →+* MvPolynomial (FinalParam I J S) F)
    let op := fun u => Q u * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J S) F)
    (MvPolynomial.map σ (sliceMatrix (fun u => (op u).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l j)).totalDegree ≤
      1 + 2*w + len*(2*(cut+D)+extra) := by
  intro Q op
  refine chosen_signed_slice_degree_map σ w op words out input ?_ hlen l j
  intro u
  refine chosen_signed_corrected_degree (Q u) right (lift u) ?_
  intro a b
  simp only [Q, Matrix.sum_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun h hh => ?_)
  have hcut := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply,totalDegree_C,add_zero]
  refine (hp u h hcut t ht m hm a i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  exact (directPsiPiece_degree c (index u h t) (q u h t) m hm).trans
    (Nat.add_le_add hcut (hq u h hcut t ht))

#print axioms chosen_signed_psi_cut_degree
end Q484.Signed.Direct
