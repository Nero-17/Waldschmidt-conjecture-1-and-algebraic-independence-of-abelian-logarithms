import Mathlib
namespace Q484.Crystal
variable {K U I V : Type} [Field K] [Fintype I] [AddCommGroup V] [Module K V]

/-- Separating matrix coefficients by linear combinations of evaluations
works for any (possibly infinite) parameter set. -/
theorem exceptionFourSeparate (f : I → U → K) (hf : LinearIndependent K f)
    (v : I → V) (S : Submodule K V)
    (h : ∀ u, (∑ i, f i u • v i) ∈ S) (i : I) : v i ∈ S := by
  classical
  let b := Module.Free.chooseBasis K (V ⧸ S)
  have hz (j : Module.Free.ChooseBasisIndex K (V ⧸ S)) :
      ∑ a, (b.repr (S.mkQ (v a)) j) • f a = 0 := by
    funext u
    have hv : S.mkQ (∑ a, f a u • v a) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (h u)
    have he := congrArg (fun x => b.repr x j) hv
    simp only [map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      map_zero, Finsupp.zero_apply,smul_eq_mul] at he
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans he
  have hv : S.mkQ (v i) = 0 := by
    apply b.repr.injective
    ext j
    simpa using Fintype.linearIndependent_iff.mp hf _ (hz j) i
  exact (Submodule.Quotient.mk_eq_zero S).mp hv

theorem exceptionFourGroupUnit {W : Type} [AddCommGroup W] [Module K W]
    (f : I → U → K) (hf : LinearIndependent K f)
    (T : U → W) (eval : W →ₗ[K] V) (v : I → V)
    (he : ∀ u, eval (T u) = ∑ i, f i u • v i)
    (c : I → K) : ∃ A ∈ Submodule.span K (Set.range T), eval A = ∑ i, c i • v i := by
  let S := (Submodule.span K (Set.range T)).map eval
  have hv : ∀ i, v i ∈ S := by
    apply exceptionFourSeparate f hf
    intro u
    rw [← he]
    exact ⟨T u,Submodule.subset_span ⟨u,rfl⟩,rfl⟩
  exact S.sum_mem fun i _ => S.smul_mem _ (hv i)

#print axioms exceptionFourGroupUnit
end Q484.Crystal
