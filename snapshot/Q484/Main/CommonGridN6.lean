import Q484.Unnumbered20.SmallGrid

namespace Q484.Unnumbered20
open Filter Asymptotics Real

theorem common_grid_exceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (d : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        ∀ (w : ∀ i : SmallGrid grid passes, SmallNode κ (m i.val.1) i.val.2
          ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i.val.1) / log 2)⌋₊ - 1))
          (D L : ℕ → ℝ),
        Tendsto D atTop atTop →
        (L =o[atTop] (fun t => log (D t))) →
        (∀ᶠ t in atTop, ∀ z, ∀ hz : z ∈ grid t, ∀ h : passes t z,
          let i : SmallGrid grid passes := ⟨(t,z),hz,h⟩
          D t ≤ (((w i).S.map (w i).g.toAddMonoidHom ⊔ (w i).T).index : ℝ) ∧
          log ((w i).B : ℝ) ≤ L t) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m,hm,hcop,he⟩ := small_grid_exceptional hp
  refine ⟨m,hm,hcop,?_⟩
  intro κ _ _ d grid passes _ hg w D L hD hL hs
  have ht : Tendsto (fun i : SmallGrid grid passes => i.val.1)
      (smallLayers grid passes) atTop := tendsto_comap
  refine he κ d grid passes hg w (fun i => D i.val.1) (hD.comp ht) ?_ ?_
  · filter_upwards [ht.eventually hs] with i hi
    exact (hi i.val.2 i.property.1 i.property.2).1
  · rw [isLittleO_iff]
    intro c hc
    filter_upwards [ht.eventually hs, ht.eventually (hL.bound hc)] with i hi hb
    have hpos : (1 : ℝ) ≤ (w i).B := by exact_mod_cast (w i).pos
    have hle : log ((w i).B : ℝ) ≤ L i.val.1 :=
      (hi i.val.2 i.property.1 i.property.2).2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hpos)]
    exact hle.trans ((le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hb))

#print axioms common_grid_exceptional
end Q484.Unnumbered20
