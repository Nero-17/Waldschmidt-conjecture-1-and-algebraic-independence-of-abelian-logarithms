import Q484.JointCrystal.Entry75JinAtomicDeleted

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Height Q484.Crystal Q484.Smooth Q484.Scales Filter Finset
open scoped Classical
set_option maxHeartbeats 1500000

theorem entry75JinAtomicDeletedTorsion {I : Type} [LinearOrder I] [Fintype I]
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    let R := smoothR m
    ∀ [NeZero N] {G W U A A₀ : Type} [Fintype G] [DecidableEq G]
      [AddCommGroup A] [AddCommGroup A₀]
      (e : G ≃ (Fin d → ZMod N)) (shift : W → Equiv.Perm G)
      (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
      (β : killedBy N A ≃+ ZMod N × ZMod N) (Q P : I → A)
      (bad : W → U → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)),
      (∀ v u b a, (bad v u b a).card ≤ C) →
      ∃ except : W → U → Finset G,
        (∀ v u y, y ∉ except v u →
          curveBoxPointKeep idx β₀ β Q P (e y) ∧
          curveBoxPointKeep idx β₀ β 0 0 (e (shift v y)) ∧
          curveBoxChartKeep idx (bad v u) (e y)) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) := by
  filter_upwards [entry75JinAtomicDeleted idx (2 * Fintype.card I + 1 + C)] with m run
  intro k hk N R _ G W U A A₀ _ _ _ _ e shift β₀ β Q P bad hb
  let combined := fun v u b a => curveBoxFailures β₀ β Q P b a ∪ bad v u b a
  obtain ⟨except, keep, size⟩ := run k hk e shift β₀ β 0 0 combined
    (fun v u b a => (card_union_le _ _).trans
      (Nat.add_le_add (curveBoxFailures_card β₀ β Q P b a) (hb v u b a)))
  refine ⟨except,?_,size⟩
  intro v u y hy
  obtain ⟨_,torsion,good⟩ := keep v u y hy
  exact ⟨(curveBoxPointKeep_iff idx β₀ β Q P _).mpr
    (fun b h => good b (mem_union.mpr (.inl h))), torsion,
    fun b h => good b (mem_union.mpr (.inr h))⟩

#print axioms entry75JinAtomicDeletedTorsion
end Q484.HeightGrid

