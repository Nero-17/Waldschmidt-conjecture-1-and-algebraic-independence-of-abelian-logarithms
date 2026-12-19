import Q484.Scales.UniformChoice

namespace Q484.Scales.PaperScale
open Filter

/-- Fix the outer cost parameters before the scale. The second set of
parameters is allowed to depend on an arbitrary requested precision. -/
theorem uniform_tower {ι α κ : Type} [Countable ι] [Nonempty ι] [Countable κ] [Nonempty κ]
    (P : ι → α → κ → ℕ → ℕ → Prop)
    (h : ∀ m D, PaperScale m D → ∃ d, ∀ x, ∃ b, ∀ᶠ j in atTop, P d x b (m j) (D j)) :
    ∃ d, ∀ m D, PaperScale m D → ∀ x, ∃ b, ∀ᶠ j in atTop, P d x b (m j) (D j) := by
  by_contra! bad
  choose m D hs x hf using bad
  obtain ⟨a,j,sc,err,visit⟩ := diagonal (ι := ι × κ)
    (fun t => m t.1) (fun t => D t.1) (fun t => hs t.1)
    (fun t i => ¬ P t.1 (x t.1) t.2 (m t.1 i) (D t.1 i)) (fun t => hf t.1 t.2)
  obtain ⟨d,good⟩ := h _ _ sc
  obtain ⟨b,hb⟩ := good (x d)
  obtain ⟨i,hi,hgood⟩ := ((visit (d,b)).and_eventually hb).exists
  have he := err i
  rw [hi] at he hgood
  exact he hgood

/-- Fix both batches of parameters uniformly in the sequence. -/
theorem uniform_pair {ι α κ : Type} [Countable ι] [Nonempty ι] [Countable κ] [Nonempty κ]
    (P : ι → α → κ → ℕ → ℕ → Prop)
    (h : ∀ m D, PaperScale m D → ∃ d, ∀ x, ∃ b, ∀ᶠ j in atTop, P d x b (m j) (D j)) :
    ∃ d, ∀ x, ∃ b, ∀ m D, PaperScale m D → ∀ᶠ j in atTop, P d x b (m j) (D j) := by
  obtain ⟨d,hd⟩ := uniform_tower P h
  exact ⟨d,fun x => uniform (P d x) fun m D hs => hd m D hs x⟩

#print axioms uniform_tower
#print axioms uniform_pair
end Q484.Scales.PaperScale
