import Q484.Main.RationalRanks
namespace Q484.Rank
theorem actual39_coordinates {K I : Type} [Field K] [CharZero K] {d s : ℕ}
    (f : Fin d → I → K) (W : Submodule ℚ (I → ℚ))
    (b : Module.Basis (Fin s) ℚ W)
    (h : Submodule.span K (Set.range f) = Submodule.span K
      ((fun v : I → ℚ => algebraMap ℚ K ∘ v) '' (W : Set (I → ℚ)))) :
    ∃ (C : Matrix (Fin s) (Fin d) K) (B : Matrix (Fin d) (Fin s) K),
      (∀ j z, f j z = ∑ i, C i j * algebraMap ℚ K ((b i).val z)) ∧
      (∀ i z, algebraMap ℚ K ((b i).val z) = ∑ j, B j i * f j z) := by
  classical
  let p := fun i z => algebraMap ℚ K ((b i).val z)
  have hle : Submodule.span K (Set.range f) ≤ Submodule.span K (Set.range p) := by
    rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    let w : W := ⟨v,hv⟩
    have he : algebraMap ℚ K ∘ v = ∑ i, algebraMap ℚ K (b.repr w i) • p i := by
      funext z
      have hw := congrArg W.subtype (b.sum_repr w)
      rw [map_sum] at hw
      have hz : (∑ i, b.repr w i * (b i).val z) = v z := by
        simpa only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Submodule.subtype_apply, w] using congrFun hw z
      rw [Function.comp_apply, ← hz, map_sum, Finset.sum_apply]
      simp only [map_mul, Pi.smul_apply, smul_eq_mul, p]
    change algebraMap ℚ K ∘ v ∈ Submodule.span K (Set.range p)
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hf : ∀ j, ∃ c : Fin s → K, ∑ i, c i • p i = f j := by
    intro j
    exact (Submodule.mem_span_range_iff_exists_fun K).mp (hle (Submodule.subset_span ⟨j,rfl⟩))
  have hp : ∀ i, ∃ c : Fin d → K, ∑ j, c j • f j = p i := by
    intro i
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [h]
    exact Submodule.subset_span ⟨(b i).val,(b i).property,rfl⟩
  choose c hc using hf
  choose a ha using hp
  refine ⟨Matrix.of (fun i j => c j i),Matrix.of (fun j i => a i j),?_,?_⟩
  · intro j z
    simpa only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p] using
      (congrFun (hc j) z).symm
  · intro i z
    simpa only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p] using
      (congrFun (ha i) z).symm
end Q484.Rank
