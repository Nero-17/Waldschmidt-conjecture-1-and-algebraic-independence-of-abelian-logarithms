import Q484.Crystal.ExceptionIsogN6
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal
open scoped Classical

theorem firstManyUpper (k : Type) [Field k] {K α D : Type} [Field K] [Algebra k K]
    (N : α → D → Frame K) (t : Finset α)
    (betti : ∀ i ∈ t, ∃ (B : Frame K) (A : D → Frame K), B.det ≠ 0 ∧
      (∀ d a b, A d a b ∈ Set.range (algebraMap k K)) ∧ ∀ d, B * N i d = A d * B) :
    Algebra.trdeg k (periodField k (endoEntries N) t) ≤ ((3*t.card : ℕ) : Cardinal) := by
  induction t using Finset.induction_on with
  | empty =>
    have eq : periodField k (endoEntries N) ∅ = ⊥ := by simp [periodField]
    rw [eq]
    have f := (IntermediateField.botEquiv k K).toAlgHom
    apply (trdeg_le_of_injective f f.injective).trans
    simp [trdeg_eq_zero]
  | @insert i t hi ih =>
    obtain ⟨B,A,hB,ha,he⟩ := betti i (Finset.mem_insert_self _ _)
    have hn := (cmOperatorUpper k B hB A (N i) ha he).1
    have ht := ih (fun j hj => betti j (Finset.mem_insert_of_mem hj))
    have single : periodField k (endoEntries N) {i} = cmOperatorField k (N i) := by
      have heq : (⋃ a ∈ ({i} : Finset α), endoEntries N a) = endoEntries N i := by
        ext x
        simp
      rw [periodField,heq]
      rfl
    rw [Finset.card_insert_of_notMem hi, show insert i t = {i} ∪ t by ext; simp,
      periodField_union, single, Nat.mul_add, Nat.mul_one, add_comm (3*t.card), Nat.cast_add]
    apply (defect_subadd k _ _).trans
    exact add_le_add (by simpa using hn) ht

#print axioms firstManyUpper
end Q484.Crystal.NeroFirstCopy

