import Q484.HeightFull.N7PairAll27

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Finset
open scoped Classical

theorem n7PairMoving29 {I J B : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (Q : I → B) (mark : ∀ i, K i → B) (R : ℝ)
    (budget : (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)) *
      (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) * ⌊R⌋₊^40 ≤
        Fintype.card (Multiplicative (Fin d → ZMod N))) :
    let point := fun (y : Multiplicative (Fin d → ZMod N)) (i : I) =>
      (y.toAdd (e.symm (.inl ()))).val • Q i +
        (β.symm (-(rank61SingleSamplePair e (.inl i) y.toAdd))).val
    ∃ except : Finset (Multiplicative (Fin d → ZMod N)),
      except.card ≤ (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)) *
        (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) ∧
      except.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      (∀ y, y ∉ except →
        (∀ i, point y i ≠ 0 ∧ ∀ k, point y i ≠ mark i k ∧ point y i ≠ -mark i k) ∧
        ∀ j : Fin 2, rank61SingleSamplePair e (.inr j) y.toAdd ≠ 0) := by
  classical
  intro point
  let read : I ⊕ Fin 2 → ZMod N → (ZMod N × ZMod N) → B := Sum.elim
    (fun i a z => a.val • Q i + (β.symm (-z)).val)
    (fun _ _ z => (β.symm z).val)
  have inj (s : I ⊕ Fin 2) (a : ZMod N) : Function.Injective (read s a) := by
    intro z w h
    cases s with
    | inl i =>
      change a.val • Q i + (β.symm (-z)).val = a.val • Q i + (β.symm (-w)).val at h
      exact neg_injective (β.symm.injective (Subtype.ext (add_left_cancel h)))
    | inr j =>
      change (β.symm z).val = (β.symm w).val at h
      exact β.symm.injective (Subtype.ext h)
  let rows := fun s : I ⊕ Fin 2 => univ.filter fun y : Multiplicative (Fin d → ZMod N) =>
    read s (y.toAdd (e.symm (.inl ()))) (rank61SingleSamplePair e s y.toAdd) = 0
  let fee := Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2
  have single (s : I ⊕ Fin 2) : (rows s).card ≤ fee := by
    let z : ZMod N → ZMod N × ZMod N := fun a =>
      if h : ∃ v, read s a v = 0 then Classical.choose h else 0
    apply n7PairShift25 e s z
    intro y hy
    let a := y.toAdd (e.symm (.inl ()))
    have h : read s a (rank61SingleSamplePair e s y.toAdd) = 0 := (mem_filter.mp hy).2
    have ex : ∃ v, read s a v = 0 := ⟨_, h⟩
    have hz : read s a (z a) = 0 := by
      unfold z
      rw [dif_pos ex]
      exact Classical.choose_spec ex
    exact inj s a (h.trans hz.symm)
  have paid : (univ.biUnion rows).card ≤ (Fintype.card I + 2) * fee := by
    calc
      _ ≤ ∑ s, (rows s).card := card_biUnion_le
      _ ≤ ∑ _s : I ⊕ Fin 2, fee := sum_le_sum fun s _ => single s
      _ = _ := by rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
  let marked := univ.filter fun y : Multiplicative (Fin d → ZMod N) =>
    ∃ i, ∃ k : K i, point y i = mark i k ∨ point y i = -mark i k
  have bound := n7PairAll27 e β Q mark marked (fun _ hy => (mem_filter.mp hy).2)
  let exc := univ.biUnion rows ∪ marked
  have count : exc.card ≤ (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)) * fee := by
    rw [add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add paid bound)
  refine ⟨exc, count, (Nat.mul_le_mul_right _ count).trans budget, ?_⟩
  intro y hy
  have hzero : y ∉ univ.biUnion rows := fun h => hy (mem_union_left _ h)
  have hm (i : I) (k : K i) : point y i ≠ mark i k ∧ point y i ≠ -mark i k := by
    have h : ¬ (point y i = mark i k ∨ point y i = -mark i k) := by
      intro hit
      exact hy (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, k, hit⟩))
    exact ⟨fun hp => h (Or.inl hp), fun hp => h (Or.inr hp)⟩
  have nz (s : I ⊕ Fin 2) :
      read s (y.toAdd (e.symm (.inl ()))) (rank61SingleSamplePair e s y.toAdd) ≠ 0 :=
    fun h => hzero (mem_biUnion.mpr ⟨s, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  refine ⟨fun i => ⟨nz (.inl i), hm i⟩, ?_⟩
  intro j hj
  apply nz (.inr j)
  change (β.symm (rank61SingleSamplePair e (.inr j) y.toAdd)).val = 0
  rw [hj, map_zero]
  rfl

#print axioms n7PairMoving29
end Q484.HeightFull
