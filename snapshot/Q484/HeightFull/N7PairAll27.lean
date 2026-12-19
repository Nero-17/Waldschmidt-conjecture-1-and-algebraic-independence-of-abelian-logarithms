import Q484.HeightFull.N7PairMarked26

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Finset
open scoped Classical

theorem n7PairAll27 {I J B : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (Q : I → B) (mark : ∀ i, K i → B)
    (bad : Finset (Multiplicative (Fin d → ZMod N)))
    (hit : ∀ y ∈ bad, ∃ i, ∃ k : K i,
      let a := (y.toAdd (e.symm (.inl ()))).val
      let p := a • Q i + (β.symm (-(rank61SingleSamplePair e (.inl i) y.toAdd))).val
      p = mark i k ∨ p = -mark i k) :
    bad.card ≤ (2 * ∑ i, Fintype.card (K i)) *
      (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) := by
  classical
  let rows := fun s : Sigma K => bad.filter fun y =>
    let a := (y.toAdd (e.symm (.inl ()))).val
    let p := a • Q s.1 + (β.symm (-(rank61SingleSamplePair e (.inl s.1) y.toAdd))).val
    p = mark s.1 s.2 ∨ p = -mark s.1 s.2
  have cover : bad ⊆ univ.biUnion rows := by
    intro y hy
    obtain ⟨i,k,h⟩ := hit y hy
    exact mem_biUnion.mpr ⟨⟨i,k⟩, mem_univ _, mem_filter.mpr ⟨hy,h⟩⟩
  have bound (s : Sigma K) : (rows s).card ≤
      2 * (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) := by
    apply n7PairMarked26 e s.1 β (Q s.1) (mark s.1 s.2)
    intro y hy
    exact (mem_filter.mp hy).2
  calc
    _ ≤ (univ.biUnion rows).card := card_le_card cover
    _ ≤ ∑ s, (rows s).card := card_biUnion_le
    _ ≤ ∑ _s : Sigma K, 2 * (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) :=
      sum_le_sum fun s _ => bound s
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_sigma, smul_eq_mul]
      ring

#print axioms n7PairAll27
end Q484.HeightFull
