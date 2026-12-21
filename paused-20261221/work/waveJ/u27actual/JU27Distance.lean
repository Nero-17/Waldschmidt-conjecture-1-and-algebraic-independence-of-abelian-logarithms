import Mathlib

namespace Q484.U27Actual

variable {L V : Type*} [AddCommGroup L]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem finiteIndexComplexSpan (T : AddSubgroup L) [T.FiniteIndex]
    {ι : Type*} [Fintype ι] (v : Module.Basis ι ℤ T) (f : L →+ V) :
    Submodule.span ℂ (Set.range f) =
      Submodule.span ℂ (Set.range (fun i => f (v i).val)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let y : T := ⟨T.index • x, T.nsmul_index_mem x⟩
    let P := Submodule.span ℂ (Set.range (fun i => f (v i).val))
    have hy : f y.val ∈ P := by
      have h : (f.comp T.subtype) (∑ i, v.repr y i • v i) ∈ P := by
        rw [map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_zsmul]
        rw [← Int.cast_smul_eq_zsmul ℂ]
        exact P.smul_mem _ (Submodule.subset_span (⟨i, rfl⟩))
      rw [v.sum_repr] at h
      exact h
    change f (T.index • x) ∈ P at hy
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ] at hy
    have hn : (T.index : ℂ) ≠ 0 := by exact_mod_cast T.index_ne_zero
    change f x ∈ P
    simpa only [inv_smul_smul₀ hn] using P.smul_mem (T.index : ℂ)⁻¹ hy
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(v i).val, rfl⟩

theorem finiteIndexDistance (T : AddSubgroup L) [T.FiniteIndex]
    {ι : Type*} [Fintype ι] (v : Module.Basis ι ℤ T) (f : L →+ V)
    (x : V) (m : ℕ)
    (hd : Metric.infDist x (Submodule.span ℂ (Set.range f) : Set V) ≤ 1 / 2^m) :
    Metric.infDist x
      (Submodule.span ℂ (Set.range (fun i => f (v i).val)) : Set V) ≤ 1 / 2^m := by
  rw [← finiteIndexComplexSpan T v f]
  exact hd

end Q484.U27Actual
