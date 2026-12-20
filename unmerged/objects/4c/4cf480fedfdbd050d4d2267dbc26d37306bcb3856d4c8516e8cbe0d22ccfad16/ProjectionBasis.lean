import Q484.Unnumbered.Projection
import Q484.Unnumbered.ProjectionSpan
import Q484.Unnumbered.TriCons

open scoped RealInnerProductSpace
open Module
noncomputable section
namespace Q484.Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem reduced_basis (L : Submodule ℤ E) (hf : FiniteBalls L) :
    ∃ (n : ℕ) (v u : Fin n → E), LinearIndependent ℝ v ∧
    Submodule.span ℤ (Set.range v) = L ∧
    Pairwise (fun i j => ⟪u i,u j⟫ = 0) ∧
    (∀ i, v i - u i ∈ Submodule.span ℝ (v '' Set.Iio i)) ∧
    (∏ i, ‖v i‖ ≤ (2 / Real.sqrt 3) ^ (n*(n-1)/2) * ∏ i, ‖u i‖) := by
  generalize hN : finrank ℝ (Submodule.span ℝ (L : Set E)) = N
  induction N using Nat.strong_induction_on generalizing L with
  | ind N ih =>
    by_cases h : L = ⊥
    · subst L
      refine ⟨0,Fin.elim0,Fin.elim0,linearIndependent_empty_type,?_,?_,?_,?_⟩
      · simp
      · exact fun i => Fin.elim0 i
      · exact fun i => Fin.elim0 i
      · simp
    obtain ⟨x,hx,hx0,hm⟩ := shortest hf h
    obtain ⟨n,v,u,hi,hs,ho,ht,hb⟩ :=
      ih _ ((drop hx hx0).trans_eq hN) _ (finite_proj hf hx hx0 hm) rfl
    have hv (i : Fin n) : v i ∈ L.map ((proj x).restrictScalars ℤ) := by
      rw [← hs]
      exact Submodule.subset_span (Set.mem_range_self i)
    choose w hw he hl using fun i => lift hx hx0 hm (hv i)
    have hk : ∀ y ∈ L, proj x y = 0 → ∃ k : ℤ, k • x = y := by
      intro y hy hy0
      obtain ⟨k,hk⟩ := reduce hx hx0 hm hy
      rw [hy0,norm_zero,mul_zero] at hk
      exact ⟨k,(sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hk (norm_nonneg _)))).symm⟩
    obtain ⟨hlin,hspan⟩ := cons_span hx hx0 (self hx0) hk hw he hi hs
    refine ⟨n+1,Fin.cons x w,Fin.cons x u,hlin,hspan,?_⟩
    apply cons_bound ho ht hb _ _ hl
    · intro i
      rw [← he i,perp hx0]
    · intro i
      rw [← he i,proj_apply,sub_sub_cancel]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))

#print axioms reduced_basis
end Q484.Projection

