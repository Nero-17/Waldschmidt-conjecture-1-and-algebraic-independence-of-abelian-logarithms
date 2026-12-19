import Q484.Crystal.DefectField
import Q484.Crystal.DefectConjugate

namespace Q484.Crystal

theorem periodField_endoEntries_integral (k : Type) [Field k] {K : Type}
    [Field K] [CharZero K] [Algebra k K] {α D S : Type}
    (N : α → D → Matrix (Fin 2) (Fin 2) K) (inc : S → D)
    (clear : ∀ i d, ∃ n : ℕ, n ≠ 0 ∧ ∃ s, N i (inc s) = (n : K) • N i d)
    (t : Finset α) :
    periodField k (endoEntries (fun i s => N i (inc s))) t =
      periodField k (endoEntries N) t := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_iUnion, endoEntries, Set.mem_range] at hx
    obtain ⟨i, hi, ⟨s, a, b⟩, rfl⟩ := hx
    apply IntermediateField.subset_adjoin
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ⟨(inc s, a, b), rfl⟩⟩⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_iUnion, endoEntries, Set.mem_range] at hx
    obtain ⟨i, hi, ⟨d, a, b⟩, rfl⟩ := hx
    obtain ⟨n, hn, s, hs⟩ := clear i d
    let L := periodField k (endoEntries (fun i s => N i (inc s))) t
    have hm : N i (inc s) a b ∈ L := by
      apply IntermediateField.subset_adjoin
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ⟨(s, a, b), rfl⟩⟩⟩
    rw [hs, Matrix.smul_apply, smul_eq_mul] at hm
    have h := L.mul_mem (L.inv_mem (L.natCast_mem n)) hm
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)] at h
    exact h

#print axioms periodField_endoEntries_integral
end Q484.Crystal
