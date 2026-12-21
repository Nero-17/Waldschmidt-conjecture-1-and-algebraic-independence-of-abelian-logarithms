import JAENSevenDomain
open Filter Topology
namespace Q484.AddGauss

theorem jafNSeven_cross_chart_ball {V I T : Type*} [Finite I]
    [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x)
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (eligible : I → T → Prop) (X : T → I → L) (Z : T → V → I → L)
    (c : I → ℝ) (pos : ∀ i, 0 < c i)
    (sep : ∀ i P, eligible i P → c i ≤ ‖X P i‖)
    (bound : ∀ P j, ‖X P j‖ ≤ 1)
    (unit : ∀ P z, ∃ j, ‖Z P z j‖ = 1)
    (err : I → V → ℝ) (small : ∀ i, Tendsto (err i) (𝓝 0) (𝓝 0))
    (cross : ∀ i, ∀ᶠ z in 𝓝 (0 : V), ∀ P, eligible i P → ∀ j,
      ‖X P i * Z P z j - X P j * Z P z i‖ ≤ err i z) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ t : ℝ, t ≤ s →
      Set.BijOn g {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
      Set.BijOn e {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
      (∀ i P, eligible i P → ∀ x, ‖x‖ ≤ t →
        c i ≤ ‖Z P (e x) i‖ ∧ Z P (e x) i ≠ 0) ∧
      (∀ x y, ‖x‖ ≤ t → ‖y‖ ≤ t → e (x+y) = F (e x) (e y)) := by
  refine jaeNSeven_common_chart_ball F g e r hr closed hg law iso he left right
    eligible (fun i P z => c i ≤ ‖Z P z i‖ ∧ Z P z i ≠ 0) ?_
  intro i
  filter_upwards [cross i, (small i).eventually (gt_mem_nhds (pos i))] with z hz hsmall
  intro P hp
  obtain ⟨j,hj⟩ := unit P z
  have h : c i ≤ ‖Z P z i‖ := by
    by_contra! hlt
    have ha : c i ≤ ‖X P i * Z P z j‖ := by
      rw [norm_mul,hj,mul_one]
      exact sep i P hp
    have hb : ‖X P j * Z P z i‖ < c i := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bound P j)).trans_lt hlt
    have hd : ‖X P i * Z P z j - X P j * Z P z i‖ < c i :=
      (hz P hp j).trans_lt hsmall
    have hu := (IsUltrametricDist.norm_add_le_max
      (X P i * Z P z j - X P j * Z P z i) (X P j * Z P z i)).trans_lt (max_lt hd hb)
    rw [sub_add_cancel] at hu
    exact (not_lt_of_ge ha) hu
  exact ⟨h,norm_pos_iff.mp ((pos i).trans_le h)⟩

end Q484.AddGauss
