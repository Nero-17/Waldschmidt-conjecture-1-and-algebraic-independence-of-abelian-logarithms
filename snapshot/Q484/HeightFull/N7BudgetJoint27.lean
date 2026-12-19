import Q484.HeightFull.N7ForbiddenBudget26

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Finset
open scoped Classical

theorem n7BudgetJoint27 {I J U : Type} [Fintype I]
    {K : I → Type} [∀ i, Fintype (K i)] {d N M : ℕ} [NeZero N] {R : ℝ}
    (e : Fin d ≃ SingleCol I J)
    (mark : ∀ i, K i → ZMod N × ZMod N)
    (count : Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) ≤ M^2)
    (level : M * ⌊R⌋₊^20 ≤ N)
    (keep : Multiplicative (Fin d → ZMod N) → Prop) :
    let good := fun z : Fin d → ZMod N => ∀ i : I, rank61SingleSamplePair e (.inl i) z ≠ 0 ∧
      ∀ j, rank61SingleSamplePair e (.inl i) z ≠ mark i j ∧
        rank61SingleSamplePair e (.inl i) z ≠ -mark i j
    let nonzero := fun z : Fin d → ZMod N => ∀ j : Fin 2, rank61SingleSamplePair e (.inr j) z ≠ 0
    let ok := fun z => good z ∧ nonzero z
    let poles : U → I ⊕ Fin 2 → Finset (ZMod N × ZMod N) := fun _ => Sum.elim
      (fun i => insert 0 ((univ.image (mark i)) ∪ (univ.image (fun j => -mark i j))))
      (fun _ => {0})
    let except := fun u => univ.biUnion fun i => (poles u i).biUnion fun z =>
      (univ : Finset (Multiplicative (Fin d → ZMod N))).filter fun y =>
        rank61SingleSamplePair e i y.toAdd = z
    (∀ y : Multiplicative (Fin d → ZMod N), ok y.toAdd → keep y) →
    (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
    (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    (∀ z, ok z → nonzero z) := by
  classical
  intro good nonzero ok poles except retain
  have budget : ∀ u, (∑ i, (poles u i).card) * ⌊R⌋₊^40 ≤ N^2 :=
    n7ForbiddenBudget26 (R := R) (fun _ : U => mark) count level
  refine n7BadUnion25 (R := R) e good nonzero keep poles budget ?_
  intro u y fail
  by_contra h
  have avoid (i : I ⊕ Fin 2) : rank61SingleSamplePair e i y.toAdd ∉ poles u i :=
    fun hi => h ⟨i, hi⟩
  have valid : ok y.toAdd := by
    constructor
    · intro i
      refine ⟨fun hz => avoid (.inl i) (by rw [hz]; exact mem_insert_self _ _), ?_⟩
      intro j
      constructor
      · intro hj
        apply avoid (.inl i)
        rw [hj]
        exact mem_insert.mpr (.inr (mem_union_left _ (mem_image_of_mem (mark i) (mem_univ j))))
      · intro hj
        apply avoid (.inl i)
        rw [hj]
        exact mem_insert.mpr (.inr (mem_union_right _
          (mem_image_of_mem (fun k => -mark i k) (mem_univ j))))
    · intro j hz
      exact avoid (.inr j) (by simp [poles, hz])
  exact fail ⟨valid, retain y valid⟩

#print axioms n7BudgetJoint27
end Q484.HeightFull
