import Q484.JointCrystal.Arithmetic

namespace Q484.SingleCrystal
open Q484.Criterion Q484.JointCrystal NumberField

/-- The empty selection contributes the zero trace at every precision. -/
theorem trivialResidues (receiving : Prop) (q : ℕ) :
    ∃ R : Ideal (RingOfIntegers ℚ) → Subring ℚ,
      (∀ M : Ideal (RingOfIntegers ℚ), M.IsMaximal → ∀ r ∈ R M,
        ∃ b : RingOfIntegers ℚ, b ∉ M ∧ ∃ y : RingOfIntegers ℚ,
          algebraMap (RingOfIntegers ℚ) ℚ b * r = algebraMap (RingOfIntegers ℚ) ℚ y) ∧
      ∃ B : Residues receiving ℚ Unit q R,
        rawTraceArray B.s B.samples B.ξ B.A B.lift B.T = 0 := by
  let R := fun _ : Ideal (RingOfIntegers ℚ) => (algebraMap (RingOfIntegers ℚ) ℚ).range
  refine ⟨R, ?_, ?_⟩
  · intro M hM r hr
    obtain ⟨y, hy⟩ := hr
    refine ⟨1, ?_, y, by rw [map_one, one_mul, hy]⟩
    intro hone
    apply hM.ne_top
    apply top_unique
    intro w _
    simpa using M.mul_mem_left w hone
  · let B : Residues receiving ℚ Unit q R := {
      L := Unit
      s := ∅
      samples := fun _ => ∅
      ξ := 0
      A := fun _ => 0
      lift := fun _ _ => 0
      T := fun _ _ _ => 0
      c := fun _ _ => 0
      D := fun _ _ _ => ⊥
      hden := by simp
      hzero := by simp
      hcong := by simp
      hres := by simp
      hξ := fun M _ _ => ⟨0, (R M).zero_mem, by simp⟩
      hA := fun M _ _ _ => (R M).zero_mem }
    refine ⟨B, ?_⟩
    funext j
    simp [rawTraceArray, B]

end Q484.SingleCrystal
