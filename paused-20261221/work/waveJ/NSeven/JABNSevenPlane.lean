import Mathlib
namespace Q484.Curve
open Submodule Module Function
variable {K L ι κ : Type*} [Field K] [Field L]

private theorem n7_map_span (f : K →+* L) (v : ι → κ → K) (w : κ → K)
    (hw : w ∈ span K (Set.range v)) :
    (fun j => f (w j)) ∈ span L (Set.range fun i j => f (v i j)) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact subset_span ⟨i, rfl⟩
  | zero =>
    have hz : (fun j => f ((0 : κ → K) j)) = (0 : κ → L) := by
      funext j
      exact map_zero f
    rw [hz]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa [Pi.add_def] using add_mem hx hy
  | smul a x _ hx =>
    simpa [Pi.smul_def, smul_eq_mul] using
      (span L (Set.range fun i j => f (v i j))).smul_mem (f a) hx

theorem n7_rank_map_field [Fintype ι] [Fintype κ] (f : K →+* L) (A : Matrix ι κ K) :
    (A.map f).rank = A.rank := by
  classical
  obtain ⟨δ, a, ha, hs, hi⟩ := exists_linearIndependent' K A.row
  letI : Finite δ := Finite.of_injective a ha
  letI := Fintype.ofFinite δ
  have hi' : LinearIndependent L ((A.map f).row ∘ a) := by
    apply span_flip_eq_top_iff_linearIndependent.mp
    apply top_unique
    intro y _
    have hsingle (i : δ) : (Pi.single i (1 : L) : δ → L) ∈
        span L (Set.range (flip ((A.map f).row ∘ a))) := by
      have h : (Pi.single i (1 : K) : δ → K) ∈ span K (Set.range (flip (A.row ∘ a))) := by
        rw [span_flip_eq_top_iff_linearIndependent.mpr hi]
        exact mem_top
      have he : (Pi.single i (1 : L) : δ → L) =
          fun j => f ((Pi.single i (1 : K) : δ → K) j) := by
        funext j
        by_cases hji : j = i <;> simp [Pi.single_apply, hji]
      rw [he]
      exact n7_map_span f _ _ h
    have hy : y = ∑ i, y i • (Pi.single i (1 : L) : δ → L) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsingle i)
  have hs' : span L (Set.range ((A.map f).row ∘ a)) = span L (Set.range (A.map f).row) := by
    apply le_antisymm (span_mono (Set.range_comp_subset_range _ _))
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h : A.row i ∈ span K (Set.range (A.row ∘ a)) := by
      rw [hs]
      exact subset_span ⟨i, rfl⟩
    exact n7_map_span f _ _ h
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, ← hs', ← hs,
    finrank_span_eq_card hi', finrank_span_eq_card hi]
end Q484.Curve
