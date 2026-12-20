import Q484.MixedFull.CorrectedTorusClose

namespace Q484.Mixed
open MvPolynomial NormedSpace
open scoped Classical
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}

noncomputable def markedWeight (I : Type) (a : T → ℤ) (t : Fin d) (w : Fin d → F)
    (i : Fin d) : MvPolynomial (I ⊕ T) F :=
  C (w i) - if i=t then markedTorusLinear I F a else 0

omit [Fintype I] in
theorem markedWeight_degree (a : T → ℤ) (t : Fin d) (w : Fin d → F) (i : Fin d) :
    (markedWeight I a t w i).totalDegree ≤ 1 := by
  unfold markedWeight
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  split
  · unfold markedTorusLinear
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add,totalDegree_X]
  · simp

omit [Fintype I] in
theorem markedWeight_eval [Field L] (σ : F →+* L) (v : I → L) (u : T → L)
    (a : T → ℤ) (t : Fin d) (w : Fin d → F) (i : Fin d) :
    ((eval (Sum.elim v u)).comp (MvPolynomial.map σ)) (markedWeight I a t w i) =
      σ (w i) - if i=t then ∑ j, (a j : L) * u j else 0 := by
  by_cases h : i=t <;> simp [markedWeight,h,markedTorusLinear]

end Q484.Mixed
