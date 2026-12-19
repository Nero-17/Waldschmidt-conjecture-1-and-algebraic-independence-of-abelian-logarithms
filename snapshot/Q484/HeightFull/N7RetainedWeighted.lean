import Mathlib

namespace Q484.HeightFull
open scoped BigOperators

theorem n7RetainedWeightedCost
    {Place Row : Type*} [DecidableEq Row]
    (places : Finset Place) (family deleted : Finset Row) (r : ℕ)
    (weight : Place → ℝ) (cost : Place → Row → ℝ)
    (bound : ℝ) (error : Place → ℝ)
    (subset : deleted ⊆ family) (loss : deleted.card ≤ r + 2)
    (size : r + 2 < family.card)
    (nonneg : ∀ v ∈ places, 0 ≤ weight v)
    (localBound : ∀ v ∈ places,
      ∑ i ∈ family \ deleted, cost v i ≤
        ((family \ deleted).card : ℝ) * (bound + error v)) :
    0 < ((family \ deleted).card : ℝ) ∧
    (∑ i ∈ family \ deleted, ∑ v ∈ places, weight v * cost v i) /
        ((family \ deleted).card : ℝ) ≤
      (∑ v ∈ places, weight v) * bound +
        ∑ v ∈ places, weight v * error v := by
  have positive : 0 < ((family \ deleted).card : ℝ) := by
    have h : 0 < (family \ deleted).card := by
      rw [Finset.card_sdiff_of_subset subset]
      exact Nat.sub_pos_of_lt (lt_of_le_of_lt loss size)
    exact_mod_cast h
  refine ⟨positive, ?_⟩
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    _ ≤ ∑ v ∈ places, weight v * (bound + error v) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [← Finset.mul_sum, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (nonneg v hv)
      exact (div_le_iff₀ positive).mpr
        ((localBound v hv).trans_eq (mul_comm _ _))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

theorem n7FamilyRetainedWeightedBound
    {G V : Type} [Fintype G] [DecidableEq G]
    (left right bad : Finset G) (addr₁ addr₂ : Equiv.Perm G)
    (eRows : {x // x ∈ left ∧ addr₁ x ∉ bad} ≃
      {z // z ∈ right ∧ addr₂ z ∉ bad})
    (same : ∀ x, addr₂ (eRows x).val = addr₁ x.val)
    (weight cost : V → G → ℝ) (bound : V → ℝ)
    (nonneg : ∀ v y, 0 ≤ weight v y)
    (avg : ∀ v,
      (∑ x : {x // x ∈ left ∧ addr₁ x ∉ bad},
        weight v (addr₁ x.val) * cost v (addr₁ x.val)) /
      (∑ x : {x // x ∈ left ∧ addr₁ x ∉ bad},
        weight v (addr₁ x.val)) ≤ bound v) :
    ∀ v, (∑ z : {z // z ∈ right ∧ addr₂ z ∉ bad},
      weight v (addr₂ z.val) * cost v (addr₂ z.val)) ≤
      bound v * (∑ z : {z // z ∈ right ∧ addr₂ z ∉ bad},
        weight v (addr₂ z.val)) := by
  intro v
  have massEq := eRows.sum_comp
    (fun z : {z // z ∈ right ∧ addr₂ z ∉ bad} => weight v (addr₂ z.val))
  have costEq := eRows.sum_comp
    (fun z : {z // z ∈ right ∧ addr₂ z ∉ bad} =>
      weight v (addr₂ z.val) * cost v (addr₂ z.val))
  simp only [same] at massEq costEq
  rw [← massEq, ← costEq]
  have hm : 0 ≤ ∑ x : {x // x ∈ left ∧ addr₁ x ∉ bad},
      weight v (addr₁ x.val) := Finset.sum_nonneg fun x _ => nonneg v _
  rcases hm.eq_or_lt with hz | hp
  · have hw := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun x : {x // x ∈ left ∧ addr₁ x ∉ bad} =>
        weight v (addr₁ x.val))
      (fun x _ => nonneg v _)).mp hz.symm
    rw [← hz, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun x hx => by
      rw [hw x hx, zero_mul])
  · exact (div_le_iff₀ hp).mp (avg v)

theorem n7RetainedWeightedTransfer
    {G V : Type} [Fintype G] [DecidableEq G]
    (places : Finset V) (family deleted right : Finset G) (r : ℕ)
    (addr : Equiv.Perm G)
    (eRows : {x // x ∈ family ∧ x ∉ deleted} ≃
      {z // z ∈ right ∧ addr z ∉ deleted})
    (same : ∀ x, addr (eRows x).val = x.val)
    (weight : V → ℝ) (cost : V → G → ℝ)
    (bound : ℝ) (error : V → ℝ)
    (subset : deleted ⊆ family) (loss : deleted.card ≤ r + 2)
    (size : r + 2 < family.card) (nonneg : ∀ v ∈ places, 0 ≤ weight v)
    (localBound : ∀ v ∈ places, ∑ i ∈ family \ deleted, cost v i ≤
      ((family \ deleted).card : ℝ) * (bound + error v)) :
    0 < ((family \ deleted).card : ℝ) ∧
    (∑ z : {z // z ∈ right ∧ addr z ∉ deleted},
      ∑ v ∈ places, weight v * cost v (addr z.val)) ≤
      ((∑ v ∈ places, weight v) * bound + ∑ v ∈ places, weight v * error v) *
      (∑ _z : {z // z ∈ right ∧ addr z ∉ deleted}, (1 : ℝ)) := by
  obtain ⟨positive, avg⟩ := n7RetainedWeightedCost places family deleted r
    weight cost bound error subset loss size nonneg localBound
  refine ⟨positive, ?_⟩
  have transfer := n7FamilyRetainedWeightedBound family right deleted
    (Equiv.refl G) addr eRows same (fun (_ : Unit) _ => (1 : ℝ))
    (fun _ i => ∑ v ∈ places, weight v * cost v i)
    (fun _ => (∑ v ∈ places, weight v) * bound + ∑ v ∈ places, weight v * error v)
    (fun _ _ => zero_le_one) (by
      intro _
      have rows (f : G → ℝ) :
          (∑ x : {x // x ∈ family ∧ x ∉ deleted}, f x.val) =
            ∑ i ∈ family \ deleted, f i := by
        let e : {x // x ∈ family ∧ x ∉ deleted} ≃ ↥(family \ deleted) :=
          ⟨fun x => ⟨x.val, Finset.mem_sdiff.mpr x.property⟩,
           fun x => ⟨x.val, Finset.mem_sdiff.mp x.property⟩,
           fun _ => rfl, fun _ => rfl⟩
        exact (e.sum_comp (fun x => f x.val)).trans (Finset.sum_attach _ f)
      simp only [one_mul]
      change (∑ x : {x // x ∈ family ∧ x ∉ deleted},
          ∑ v ∈ places, weight v * cost v x.val) /
        (∑ _x : {x // x ∈ family ∧ x ∉ deleted}, (1 : ℝ)) ≤
        (∑ v ∈ places, weight v) * bound + ∑ v ∈ places, weight v * error v
      rw [rows (fun i => ∑ v ∈ places, weight v * cost v i), rows (fun _ => 1)]
      simpa using avg) ()
  simpa only [one_mul] using transfer

#print axioms n7RetainedWeightedTransfer
#print axioms n7RetainedWeightedCost
#print axioms n7FamilyRetainedWeightedBound
end Q484.HeightFull
