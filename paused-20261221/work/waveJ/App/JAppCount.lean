import JAppScale
import Exclude

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real
open scoped Classical

theorem excludeIndexNinthActual {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        (fun t => ((grid t).filter (fun z =>
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          Nonempty (SublatticeSideTest κ (m t) z H) ∨
          ∃ x : SmallNode κ (m t) z H,
            x.B ^ 9 < (x.S.map x.g.toAddMonoidHom ⊔ x.T).index)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m, hm, hcop, hall⟩ := excludeBothActual hp
  refine ⟨m, hm, hcop, ?_⟩
  intro κ _ _ d grid hg
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [(hall κ d grid hg).bound hε] with t ht
  refine le_trans ?_ ht
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzgrid, hztest⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hzgrid, ?_⟩
  rcases hztest with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (fwWitnessOfIndexNinth x hx)

#print axioms excludeIndexNinthActual
end Q484.Unnumbered20
