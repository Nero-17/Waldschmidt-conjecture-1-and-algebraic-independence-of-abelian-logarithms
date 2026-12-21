import Q484.Signed.SecondField

namespace Q484.Signed

theorem regulator_field_and_independence
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x y : Bool → L) (d t s : K) (r : Bool → K)
    (hx : AlgebraicIndependent K x) (hs : s ≠ 0) (ht : t ≠ 0)
    (hB : x true ≠ 0) (hr : r true ≠ r false)
    (hy : ∀ i, y i = algebraMap K L s * (algebraMap K L d +
      ((x false - algebraMap K L (r i)) / x true) * algebraMap K L t)) :
    IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range x) ∧
    AlgebraicIndependent K y := by
  let F := IntermediateField.adjoin K (Set.range y)
  let E := IntermediateField.adjoin K (Set.range x)
  have hS : algebraMap K L s ≠ 0 := fun h =>
    hs ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have hT : algebraMap K L t ≠ 0 := fun h =>
    ht ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have hc (i : Bool) : (x false - algebraMap K L (r i)) / x true ∈ F := by
    have he : (x false - algebraMap K L (r i)) / x true =
        (y i / algebraMap K L s - algebraMap K L d) / algebraMap K L t := by
      rw [hy, mul_div_cancel_left₀ _ hS, add_sub_cancel_left, mul_div_cancel_right₀ _ hT]
    rw [he]
    exact F.div_mem (F.sub_mem (F.div_mem (IntermediateField.subset_adjoin K _
      (Set.mem_range_self i)) (F.algebraMap_mem s)) (F.algebraMap_mem d)) (F.algebraMap_mem t)
  have hbf : x true ∈ F := by
    have hn : algebraMap K L (r true) - algebraMap K L (r false) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hr ((algebraMap K L).injective h))
    have he : x true = (algebraMap K L (r true) - algebraMap K L (r false)) /
        ((x false - algebraMap K L (r false)) / x true -
         (x false - algebraMap K L (r true)) / x true) := by
      rw [← sub_div, show x false - algebraMap K L (r false) -
        (x false - algebraMap K L (r true)) =
        algebraMap K L (r true) - algebraMap K L (r false) by ring]
      field_simp [hn,hB]
    rw [he]
    exact F.div_mem (F.sub_mem (F.algebraMap_mem _) (F.algebraMap_mem _))
      (F.sub_mem (hc false) (hc true))
  have hxf (i : Bool) : x i ∈ F := by
    cases i
    · have h := F.add_mem (F.mul_mem (hc false) hbf) (F.algebraMap_mem (r false))
      rwa [div_mul_cancel₀ _ hB, sub_add_cancel] at h
    · exact hbf
  have hxe (i : Bool) : x i ∈ E := IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  refine ⟨le_antisymm ?_ ?_, second_field_independent hx hxf⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [hy]
    exact E.mul_mem (E.algebraMap_mem _) (E.add_mem (E.algebraMap_mem _)
      (E.mul_mem (E.div_mem (E.sub_mem (hxe false) (E.algebraMap_mem _)) (hxe true))
        (E.algebraMap_mem _)))
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hxf i

end Q484.Signed
