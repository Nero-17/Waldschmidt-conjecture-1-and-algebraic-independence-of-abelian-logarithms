import JAppGrid

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real
open scoped Classical

/-- Both obstructions hold on the same sequence, chosen before the scale. -/
theorem initialGridSimultaneousObstructions {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∃ z : ℕ → ℤ,
        (∀ᶠ t in atTop, 0 ≤ z t ∧ z t < (m t : ℤ) ∧
          ¬ Nonempty (SublatticeSideTest κ (m t) (z t)
            ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))) ∧
        ∀ (q : ∀ t, SmallNode κ (m t) (z t)
            ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))
          (D : ℕ → ℝ),
          (∀ᶠ t in atTop, 1 < D t) →
          (∀ᶠ t in atTop, D t ≤
            (((q t).S.map (q t).g.toAddMonoidHom ⊔ (q t).T).index : ℝ)) →
          ¬ ((fun t => log ((q t).B : ℝ)) =o[atTop] (fun t => log (D t))) := by
  obtain ⟨m, hm, hcop, hall⟩ := initialGridAvoidPass hp
  refine ⟨m, hm, hcop, ?_⟩
  intro κ _ _
  obtain ⟨z, hz⟩ := hall κ
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [hz] with t ht
    refine ⟨ht.1, ht.2.1, ?_⟩
    rintro ⟨s⟩
    exact ht.2.2 (sublatticePass s)
  · intro q D hD hd
    exact noSmallNodeScaleOnAvoidingSequence (κ := κ) (m := m) (z := z)
      (hz.mono fun _ ht => ht.2.2) q hD hd

#print axioms initialGridSimultaneousObstructions
end Q484.Unnumbered20
