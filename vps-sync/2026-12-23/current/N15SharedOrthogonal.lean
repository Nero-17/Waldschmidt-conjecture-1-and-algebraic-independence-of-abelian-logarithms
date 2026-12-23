import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace Q484.OneEquation
open Module Submodule InnerProductSpace
open scoped RealInnerProductSpace

theorem n15_shared_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E →L[ℝ] ℝ) {n : ℕ}
    (v : Fin (n+1) → E) (w : Fin n → LinearMap.ker Φ.toLinearMap)
    (_hv : LinearIndependent ℝ v) (_hw : LinearIndependent ℝ w)
    (initialBasis : ∀ i : Fin n, v i.castSucc = (w i : E)) :
    ∃ (u : Fin (n+1) → E) (t : Fin n → LinearMap.ker Φ.toLinearMap),
      (Pairwise fun i j => ⟪u i,u j⟫ = 0) ∧
      (∀ i, v i - u i ∈ span ℝ (v '' Set.Iio i)) ∧
      (Pairwise fun i j => ⟪t i,t j⟫ = 0) ∧
      (∀ i, w i - t i ∈ span ℝ (w '' Set.Iio i)) ∧
      ∀ i : Fin n, u i.castSucc = (t i : E) := by
  classical
  let u := gramSchmidt ℝ v
  have ho : Pairwise fun i j => ⟪u i,u j⟫ = 0 :=
    gramSchmidt_pairwise_orthogonal ℝ v
  have ht : ∀ i, v i - u i ∈ span ℝ (v '' Set.Iio i) := by
    intro i
    rw [← span_gramSchmidt_Iio ℝ v i]
    unfold u
    rw [gramSchmidt_def'' ℝ v i, add_sub_cancel_left]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  let K := LinearMap.ker Φ.toLinearMap
  have pre (i : Fin n) :
      v i.castSucc - u i.castSucc ∈ (span ℝ (w '' Set.Iio i)).map K.subtype := by
    rw [Submodule.map_span]
    refine (span_mono ?_) (ht i.castSucc)
    rintro _ ⟨j,hj,rfl⟩
    have hji : j < i.castSucc := hj
    obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last
      (ne_of_lt (hji.trans (Fin.castSucc_lt_last i)))
    exact ⟨w k, ⟨k, show k < i from Fin.castSucc_lt_castSucc_iff.mp hji, rfl⟩,
      (initialBasis k).symm⟩
  have hex (i : Fin n) : ∃ z : K, z ∈ span ℝ (w '' Set.Iio i) ∧
      (z : E) = v i.castSucc - u i.castSucc := pre i
  choose z hz he using hex
  let t := fun i => w i - z i
  have common (i : Fin n) : u i.castSucc = (t i : E) := by
    change u i.castSucc = (w i : E) - (z i : E)
    rw [he, ← initialBasis, sub_sub_cancel]
  refine ⟨u,t,ho,ht,?_,?_,common⟩
  · intro i j hij
    change ⟪(t i : E),(t j : E)⟫ = 0
    rw [← common, ← common]
    exact ho (fun h => hij (Fin.castSucc_injective n h))
  · intro i
    unfold t
    rw [sub_sub_cancel]
    exact hz i
end Q484.OneEquation
