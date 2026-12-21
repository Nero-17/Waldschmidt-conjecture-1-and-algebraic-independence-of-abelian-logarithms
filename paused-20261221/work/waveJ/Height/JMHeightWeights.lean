import JLHeightSup

namespace Q484.AddChange
open NumberField

variable {F I J : Type*} [Field F] [NumberField F]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

noncomputable def projectivePlaceSum (S : Finset (FinitePlace F)) (x : I → F) : ℝ :=
  (∑ v : InfinitePlace F, (v.mult : ℝ) *
    Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i)))) +
  ∑ v ∈ S, Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i)))

theorem projectivePlaceSum_mul (S : Finset (FinitePlace F))
    (x : I → F) (y : J → F) (b : I) (c : J) (hb : x b ≠ 0) (hc : y c ≠ 0) :
    projectivePlaceSum S (fun p : I × J => x p.1 * y p.2) =
      projectivePlaceSum S x + projectivePlaceSum S y := by
  unfold projectivePlaceSum
  rw [add_add_add_comm (∑ v : InfinitePlace F, (v.mult : ℝ) *
    Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i)))) _ _ _,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    rw [← mul_add]
    exact congrArg (fun t : ℝ => (v.mult : ℝ) * t)
      (localHeight_log_sup_mul v.val x y b c hb hc)
  · apply Finset.sum_congr rfl
    intro v _
    exact localHeight_log_sup_mul v.val x y b c hb hc

#print axioms projectivePlaceSum_mul
end Q484.AddChange
