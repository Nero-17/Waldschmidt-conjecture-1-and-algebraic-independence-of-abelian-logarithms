import Q484.HeightFull.N7PairAll27

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Finset
open scoped Classical

theorem n7PairExcept28 {I J B U : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (Q : I → B) (mark : ∀ i, K i → B)
    (other : U → Finset (Multiplicative (Fin d → ZMod N)))
    (fee : U → ℕ) (R : ℝ) (paid : ∀ u, (other u).card ≤ fee u)
    (budget : ∀ u, ((2 * ∑ i, Fintype.card (K i)) *
      (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) + fee u) * ⌊R⌋₊^40 ≤
        Fintype.card (Multiplicative (Fin d → ZMod N))) :
    let point := fun (y : Multiplicative (Fin d → ZMod N)) (i : I) =>
      (y.toAdd (e.symm (.inl ()))).val • Q i +
        (β.symm (-(rank61SingleSamplePair e (.inl i) y.toAdd))).val
    ∃ except : U → Finset (Multiplicative (Fin d → ZMod N)),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
      (∀ u y, y ∉ except u → y ∉ other u ∧
        ∀ i k, point y i ≠ mark i k ∧ point y i ≠ -mark i k) := by
  classical
  intro point
  let marked := univ.filter fun y : Multiplicative (Fin d → ZMod N) =>
    ∃ i, ∃ k : K i, point y i = mark i k ∨ point y i = -mark i k
  have bound := n7PairAll27 e β Q mark marked (fun _ hy => (mem_filter.mp hy).2)
  refine ⟨fun u => marked ∪ other u, ?_, ?_⟩
  · intro u
    exact (Nat.mul_le_mul_right _ ((card_union_le marked (other u)).trans
      (Nat.add_le_add bound (paid u)))).trans (budget u)
  · intro u y hy
    refine ⟨fun h => hy (mem_union_right _ h), ?_⟩
    intro i k
    have h : ¬ (point y i = mark i k ∨ point y i = -mark i k) := by
      intro hit
      exact hy (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, i, k, hit⟩))
    exact ⟨fun hp => h (Or.inl hp), fun hp => h (Or.inr hp)⟩

#print axioms n7PairExcept28
end Q484.HeightFull
