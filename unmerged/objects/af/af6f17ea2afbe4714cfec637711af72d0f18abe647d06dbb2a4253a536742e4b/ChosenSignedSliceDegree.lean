import Q484.SignedFull.DirectFinalJetProductDegree
import Q484.SignedFull.DirectFinalJetSignedSlot
import Q484.Upper.PolyWordDegree

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Tensor Q484.Upper MvPolynomial
variable {I J S F E Z W X₀ Y : Type} [Field F] [Field E] [Fintype X₀] [DecidableEq X₀]

theorem chosen_signed_slice_degree (w : ℕ)
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    {n d : ℕ} (hdeg : ∀ z i j, (op z i j).totalDegree ≤ d)
    (hlen : ∀ t, (words t).length ≤ n) (l : W × Y) (k : Y) :
    (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l k).totalDegree ≤
      1 + 2*w + n*d := by
  have hs : (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr).totalDegree ≤ 1 + 2*w := by
    unfold manyScalarPolynomial
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X_pow])
  rw [sliceMatrix, Matrix.of_apply, Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,add_zero]; exact hs)
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply,totalDegree_C,add_zero]
  have hop : ∀ z i j, ((op z).map (rename signedSlot) i j).totalDegree ≤ d :=
    fun z i j => (totalDegree_rename_le _ _).trans (hdeg z i j)
  exact (polyWordDegree _ (words l.1) hop i j).trans (Nat.mul_le_mul_right _ (hlen _))

theorem chosen_signed_slice_degree_map (σ : F →+* E) (w : ℕ)
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    {n d : ℕ} (hdeg : ∀ z i j, (op z i j).totalDegree ≤ d)
    (hlen : ∀ t, (words t).length ≤ n) (l : W × Y) (k : Y) :
    (MvPolynomial.map σ (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l k)).totalDegree ≤
      1 + 2*w + n*d := by
  unfold totalDegree
  rw [support_map_of_injective _ σ.injective]
  exact chosen_signed_slice_degree w op words out input hdeg hlen l k

#print axioms chosen_signed_slice_degree_map
end Q484.HeightGrid
