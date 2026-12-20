import Mathlib
open scoped RealInnerProductSpace

namespace Q484.Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cons_bound {n : ℕ} {x : E} {v u w : Fin n → E}
    (ho : Pairwise (fun i j => ⟪u i,u j⟫ = 0))
    (ht : ∀ i, v i - u i ∈ Submodule.span ℝ (v '' Set.Iio i))
    (hb : ∏ i, ‖v i‖ ≤ (2 / Real.sqrt 3) ^ (n*(n-1)/2) * ∏ i, ‖u i‖)
    (hp : ∀ i, ⟪x,v i⟫ = 0)
    (hw : ∀ i, w i - v i ∈ Submodule.span ℝ {x})
    (hl : ∀ i, ‖w i‖ ≤ (2 / Real.sqrt 3) * ‖v i‖) :
    Pairwise (fun i j => ⟪Fin.cons (α := fun _ : Fin (n+1) => E) x u i,Fin.cons (α := fun _ : Fin (n+1) => E) x u j⟫ = 0) ∧
    (∀ i, Fin.cons (α := fun _ : Fin (n+1) => E) x w i - Fin.cons (α := fun _ : Fin (n+1) => E) x u i ∈ Submodule.span ℝ (Fin.cons (α := fun _ : Fin (n+1) => E) x w '' Set.Iio i)) ∧
    (∏ i, ‖Fin.cons (α := fun _ : Fin (n+1) => E) x w i‖ ≤ (2 / Real.sqrt 3)^((n+1)*n/2) * ∏ i, ‖Fin.cons (α := fun _ : Fin (n+1) => E) x u i‖) := by
  have hu (i : Fin n) : ⟪x,u i⟫ = 0 := by
    have h : Submodule.span ℝ (v '' Set.Iio i) ≤ LinearMap.ker (innerₗ E x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,_,rfl⟩
      exact hp j
    have h' : ⟪x,v i - u i⟫ = 0 := h (ht i)
    simpa [inner_sub_right, hp] using h'
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa only [Fin.cons_zero,Fin.cons_succ] using hu _
    · rw [real_inner_comm,Fin.cons_zero,Fin.cons_succ]; exact hu _
    · simp only [Fin.cons_succ]
      exact ho (fun h => hij (congrArg Fin.succ h))
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ]
      let S := Submodule.span ℝ (Fin.cons (α := fun _ : Fin (n+1) => E) x w '' Set.Iio i.succ)
      have hx : Submodule.span ℝ {x} ≤ S := by
        apply Submodule.span_le.mpr
        rintro _ (rfl : _ = x)
        exact Submodule.subset_span ⟨0,Fin.succ_pos i,Fin.cons_zero ..⟩
      have hv : Submodule.span ℝ (v '' Set.Iio i) ≤ S := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        have hwj : w j ∈ S := Submodule.subset_span
          ⟨j.succ,Nat.succ_lt_succ (show j.val < i.val from hj),Fin.cons_succ ..⟩
        simpa using S.sub_mem hwj (hx (hw j))
      exact (sub_add_sub_cancel (w i) (v i) (u i)) ▸ S.add_mem (hx (hw i)) (hv (ht i))
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun i => ‖Fin.cons (α := fun _ : Fin (n+1) => E) x u i‖)]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have hs := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (w i)) (fun i _ => hl i)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hs
    have he : (n+1)*n/2 = n + n*(n-1)/2 := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      have : n ≤ n*n := Nat.le_mul_self n
      omega
    rw [he,pow_add]
    refine (mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (norm_nonneg x)).trans_eq ?_
    ring

end Q484.Projection

#print axioms Q484.Projection.cons_bound
