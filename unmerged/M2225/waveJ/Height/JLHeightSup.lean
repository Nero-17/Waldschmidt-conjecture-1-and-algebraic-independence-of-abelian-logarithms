import Q484.HeightSilvermanGeometric

namespace Q484.AddChange

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem localHeight_sup_mul (v : AbsoluteValue F ℝ) (x : I → F) (y : J → F) :
    Finset.univ.sup' Finset.univ_nonempty (fun p : I × J => v (x p.1 * y p.2)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i)) *
      Finset.univ.sup' Finset.univ_nonempty (fun j => v (y j)) := by
  obtain ⟨i, hi, ei⟩ := Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (fun i => v (x i))
  obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (fun j => v (y j))
  apply le_antisymm
  · apply Finset.sup'_le
    intro p _
    rw [map_mul]
    exact mul_le_mul (Finset.le_sup' (fun i => v (x i)) (Finset.mem_univ p.1))
      (Finset.le_sup' (fun j => v (y j)) (Finset.mem_univ p.2))
      (v.nonneg _) (le_trans (v.nonneg (x i)) (Finset.le_sup' (fun i => v (x i)) hi))
  · rw [ei, ej, ← map_mul]
    exact Finset.le_sup' (fun p : I × J => v (x p.1 * y p.2)) (Finset.mem_univ (i,j))

theorem localHeight_log_sup_mul (v : AbsoluteValue F ℝ) (x : I → F) (y : J → F)
    (b : I) (c : J) (hb : x b ≠ 0) (hc : y c ≠ 0) :
    Real.log (Finset.univ.sup' Finset.univ_nonempty (fun p : I × J => v (x p.1 * y p.2))) =
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i))) +
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun j => v (y j))) := by
  rw [localHeight_sup_mul]
  apply Real.log_mul
  · exact ne_of_gt (lt_of_lt_of_le (v.pos hb)
      (Finset.le_sup' (fun i => v (x i)) (Finset.mem_univ b)))
  · exact ne_of_gt (lt_of_lt_of_le (v.pos hc)
      (Finset.le_sup' (fun j => v (y j)) (Finset.mem_univ c)))

#print axioms localHeight_log_sup_mul
end Q484.AddChange
