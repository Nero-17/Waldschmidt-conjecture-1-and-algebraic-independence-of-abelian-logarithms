import Q484.JointCrystal.ManyArithmeticFinalSlot

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Signed.Direct Q484.CrystalFull Q484.Crystal MvPolynomial

variable {I J S U X F : Type} [Field F] [Fintype X]

theorem chosen_signed_corrected_degree (P : Matrix X X (MvPolynomial U F))
    (right lift : Matrix X X F) {d : ℕ} (hd : ∀ i j, (P i j).totalDegree ≤ d)
    (i j : X) :
    ((P * right.map (C : F →+* MvPolynomial U F) +
      lift.map (C : F →+* MvPolynomial U F)) i j).totalDegree ≤ d := by
  rw [Matrix.add_apply, Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply, totalDegree_C, add_zero]
  exact hd i k

theorem chosen_signed_corrected_degree_rename (P : Matrix X X (MvPolynomial (FinalParam I J S) F))
    (right lift : Matrix X X F) {d : ℕ} (hd : ∀ i j, (P i j).totalDegree ≤ d)
    (i j : X) :
    ((P * right.map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      lift.map (C : F →+* MvPolynomial (FinalParam I J S) F)).map
        (rename signedSlot) i j).totalDegree ≤ d :=
  (totalDegree_rename_le _ _).trans (chosen_signed_corrected_degree P right lift hd i j)

#print axioms chosen_signed_corrected_degree
#print axioms chosen_signed_corrected_degree_rename
end Q484.HeightGrid
