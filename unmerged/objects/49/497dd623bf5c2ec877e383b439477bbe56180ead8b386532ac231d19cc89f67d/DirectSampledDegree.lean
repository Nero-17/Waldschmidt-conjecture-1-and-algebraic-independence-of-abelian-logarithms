import Q484.SignedFull.RightSliceBounds
import Q484.SignedFull.DirectSampledOpsPair

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.MovingCompare Q484.Smooth Q484.Spectral MvPolynomial
open scoped Classical

theorem sampled_degree {F V X S Z A : Type} [Field F] [Fintype X] [DecidableEq X]
    (letters : S → Matrix X X (MvPolynomial V F)) (digits : Z → A → List S)
    (w : Z → A → F) (c : Z → Matrix X X F) (T : Finset A)
    {p d : ℕ} (hl : ∀ t a, a ∈ T → (digits t a).length ≤ p)
    (hd : ∀ a i j, (letters a i j).totalDegree ≤ d) :
    let poly := fun t => (∑ a ∈ T, (C (w t a) : MvPolynomial V F) •
      ((digits t a).map letters).prod) + (c t).map C
    ∀ t i j, (poly t i j).totalDegree ≤ p*d := by
  intro poly t i j
  unfold poly
  rw [Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [Matrix.smul_apply,smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (polyWordDegree letters (digits t a) hd i j).trans (Nat.mul_le_mul_right _ (hl t a ha))

#print axioms sampled_degree
end Q484.Signed.Direct
