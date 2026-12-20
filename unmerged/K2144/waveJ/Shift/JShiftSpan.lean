import IntegralSection

open Module
namespace Q484.Unnumbered
noncomputable section

variable {b : ℕ} (B : Basis (Fin b) ℝ (EuclideanSpace ℝ (Fin b)))

theorem rational_row_integral_multiple (r : Fin b → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧
      (d : ℝ) • (∑ j, (r j : ℝ) • B j) ∈ Submodule.span ℤ (Set.range B) := by
  refine ⟨∏ j, (r j).den, Finset.prod_ne_zero_iff.mpr
    (fun j _ => (r j).den_nz), ?_⟩
  rw [Finset.smul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [smul_smul]
  have he : ((∏ i, (r i).den : ℕ) : ℝ) * (r j : ℝ) =
      (((∏ i ∈ Finset.univ.erase j, (r i).den : ℕ) : ℤ) * (r j).num : ℤ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (r i).den)
      (Finset.mem_univ j), Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    have hn : ((r j).den : ℝ) ≠ 0 := by exact_mod_cast (r j).den_nz
    field_simp
  rw [he, Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem rational_rows_section_full {ι : Type*} (r : ι → Fin b → ℚ) :
    IsZLattice ℝ (integralSection B
      (Submodule.span ℝ (Set.range (fun i => ∑ j, (r i j : ℝ) • B j)))) := by
  choose d hd hm using fun i => rational_row_integral_multiple B (r i)
  apply sectionFull B _ (s := Set.range
    (fun i => (d i : ℝ) • (∑ j, (r i j : ℝ) • B j)))
  · rintro _ ⟨i, rfl⟩
    exact hm i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hn : (d i : ℝ) ≠ 0 := by exact_mod_cast hd i
    have h := Submodule.smul_mem
      (Submodule.span ℝ (Set.range (fun t => (d t : ℝ) • (∑ j, (r t j : ℝ) • B j))))
      (d i : ℝ)⁻¹ (Submodule.subset_span (Set.mem_range_self i))
    rw [inv_smul_smul₀ hn] at h
    exact h

end
end Q484.Unnumbered
