import Q484.Unnumbered20.SmallUse

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real

abbrev SmallGrid (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop) :=
  {x : ℕ × ℤ // x.2 ∈ grid x.1 ∧ passes x.1 x.2}

abbrev smallLayers (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop) :=
  Filter.comap (fun i : SmallGrid grid passes => i.val.1) atTop

theorem small_grid {κ : Type} [Fintype κ] [DecidableEq κ]
    {grid : ℕ → Finset ℤ} {passes : ℕ → ℤ → Prop} {m : ℕ → ℕ} {H : ℕ → ℤ}
    (p : ∀ i : SmallGrid grid passes, SmallNode κ (m i.val.1) i.val.2 (H i.val.1))
    {D : SmallGrid grid passes → ℝ}
    (hD : Tendsto D (smallLayers grid passes) atTop)
    (hd : ∀ᶠ i in smallLayers grid passes,
      D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[smallLayers grid passes] (fun i => log (D i))) :
    ∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z → Nonempty (EqualSideTest κ (m t) z (H t)) := by
  have hall : ∀ᶠ i in smallLayers grid passes,
      Nonempty (EqualSideTest κ (m i.val.1) i.val.2 (H i.val.1)) := by
    filter_upwards [hd, hD.eventually (eventually_gt_atTop (1 : ℝ)),
        (hB.const_mul_left (9 : ℝ)).bound (by norm_num : (0 : ℝ) < 1)] with i hi h1 hb
    change ‖9 * log ((p i).B : ℝ)‖ ≤ 1 * ‖log (D i)‖ at hb
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos h1)] at hb
    exact (p i).test h1 hi ((le_abs_self _).trans hb)
  unfold smallLayers at hall
  have hP := Filter.eventually_comap.mp hall
  filter_upwards [hP] with t ht
  intro z hz hpass
  exact ht ⟨(t,z),hz,hpass⟩ rfl

#print axioms small_grid
theorem small_grid_exceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (d : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        ∀ (w : ∀ i : SmallGrid grid passes, SmallNode κ (m i.val.1) i.val.2
          ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i.val.1) / log 2)⌋₊ - 1))
          (D : SmallGrid grid passes → ℝ),
        Tendsto D (smallLayers grid passes) atTop →
        (∀ᶠ i in smallLayers grid passes,
          D i ≤ (((w i).S.map (w i).g.toAddMonoidHom ⊔ (w i).T).index : ℝ)) →
        ((fun i => log ((w i).B : ℝ)) =o[smallLayers grid passes] (fun i => log (D i))) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m,hm,hp',he⟩ := equal_side_exceptional hp
  refine ⟨m,hm,hp',?_⟩
  intro κ _ _ d grid passes _ hg w D hD hd hB
  apply he κ d grid passes hg
  exact small_grid (m := m) (H := fun t =>
    (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1) w hD hd hB

#print axioms small_grid_exceptional
end Q484.Unnumbered20

