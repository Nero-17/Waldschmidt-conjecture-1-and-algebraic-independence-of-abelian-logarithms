import Q484.Appendix25.ScalePass

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real
open scoped Classical

theorem excludeScalePass {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ → ℕ} {grid : ℕ → Finset ℤ}
    (count : (fun t => ((grid t).filter (appASamplePass κ (m t))).card : ℕ → ℝ)
      =o[atTop] (fun t => (m t : ℝ)))
    (fw : ℕ → Finset ℤ)
    (inside : ∀ᶠ t in atTop, fw t ⊆ grid t)
    (p : ∀ i : (Σ t, ↥(fw t)), SmallNode κ (m i.1) i.2.val
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i.1) / log 2)⌋₊ - 1))
    (D : (Σ t, ↥(fw t)) → ℝ)
    (hD : ∀ᶠ i in Filter.comap (fun i : (Σ t, ↥(fw t)) => i.1) atTop, 1 < D i)
    (hd : ∀ᶠ i in Filter.comap (fun i : (Σ t, ↥(fw t)) => i.1) atTop,
      D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[Filter.comap (fun i : (Σ t, ↥(fw t)) => i.1) atTop] (fun i => log (D i))) :
    (fun t => ((grid t).filter (fun z => z ∈ fw t ∨
      Nonempty (SublatticeSideTest κ (m t) z
        ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1)))).card : ℕ → ℝ)
      =o[atTop] (fun t => (m t : ℝ)) := by
  have pass := fwScalePass (m := fun i : (Σ t, ↥(fw t)) => m i.1)
    (z := fun i => i.2.val) p hD hd hB
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp pass
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hs, count.bound hε, inside] with t ht hcount hi
  refine le_trans ?_ hcount
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzgrid, hztest⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hzgrid, ?_⟩
  rcases hztest with h | hq
  · exact @hsub ⟨t, ⟨z, h⟩⟩ ht
  · obtain ⟨q⟩ := hq
    exact sublatticePass q



theorem excludeBothActual {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        (fun t => ((grid t).filter (fun z =>
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          Nonempty (SublatticeSideTest κ (m t) z H) ∨
          Nonempty (FWSideTest κ (m t) z H))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m, hm, hcop, hall⟩ := appA_common_exceptional hp
  refine ⟨m, hm, hcop, ?_⟩
  intro κ _ _ d grid hg
  apply hall κ d grid _ hg
  filter_upwards with t
  intro z _ h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))

#print axioms excludeBothActual
end Q484.Unnumbered20

