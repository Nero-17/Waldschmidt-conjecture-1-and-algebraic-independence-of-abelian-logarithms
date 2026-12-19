import Q484.HeightFull.N7BudgetJoint27

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Finset
open scoped Classical

theorem n7BudgetKeep28 {I J U : Type} [Fintype I]
    {K : I → Type} [∀ i, Fintype (K i)] {d N M : ℕ} [NeZero N] {R : ℝ}
    (e : Fin d ≃ SingleCol I J)
    (mark : ∀ i, K i → ZMod N × ZMod N)
    (count : Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) ≤ M^2)
    (level : M * (2 * ⌊R⌋₊)^20 ≤ N)
    (keep : Multiplicative (Fin d → ZMod N) → Prop)
    (lost : U → Finset (Multiplicative (Fin d → ZMod N)))
    (fees : ∀ u, 2 * ((lost u).card * ⌊R⌋₊^40) ≤
      Fintype.card (Multiplicative (Fin d → ZMod N)))
    (retain : ∀ u y, y ∉ lost u → keep y) :
    let good := fun z : Fin d → ZMod N => ∀ i : I, rank61SingleSamplePair e (.inl i) z ≠ 0 ∧
      ∀ j, rank61SingleSamplePair e (.inl i) z ≠ mark i j ∧
        rank61SingleSamplePair e (.inl i) z ≠ -mark i j
    let nonzero := fun z : Fin d → ZMod N => ∀ j : Fin 2, rank61SingleSamplePair e (.inr j) z ≠ 0
    let ok := fun z => good z ∧ nonzero z
    ∃ except : U → Finset (Multiplicative (Fin d → ZMod N)),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
      (∀ z, ok z → nonzero z) := by
  classical
  intro good nonzero ok
  let poles : U → I ⊕ Fin 2 → Finset (ZMod N × ZMod N) := fun _ => Sum.elim
    (fun i => insert 0 ((univ.image (mark i)) ∪ (univ.image (fun j => -mark i j))))
    (fun _ => {0})
  let bad := fun u => univ.biUnion fun i => (poles u i).biUnion fun z =>
    (univ : Finset (Multiplicative (Fin d → ZMod N))).filter fun y =>
      rank61SingleSamplePair e i y.toAdd = z
  have h := n7BudgetJoint27 (U := U) (R := ((2 * ⌊R⌋₊ : ℕ) : ℝ)) e mark count
    (by simpa only [Nat.floor_natCast] using level) (fun _ => True) (fun _ _ => trivial)
  refine ⟨fun u => bad u ∪ lost u, ?_, ?_, fun _ hz => hz.2⟩
  · intro u
    have raw : (bad u).card * (2 * ⌊R⌋₊)^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) := by
      simpa only [Nat.floor_natCast] using h.1 u
    rw [mul_pow, mul_left_comm] at raw
    have extra := fees u
    refine (Nat.mul_le_mul_right _ (card_union_le (bad u) (lost u))).trans ?_
    rw [Nat.add_mul]
    omega
  · intro u y hy
    exact ⟨(h.2.1 u y (fun hb => hy (mem_union_left _ hb))).1,
      retain u y (fun hl => hy (mem_union_right _ hl))⟩

#print axioms n7BudgetKeep28
end Q484.HeightFull
