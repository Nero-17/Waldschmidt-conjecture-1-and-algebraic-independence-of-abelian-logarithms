import JAGNSevenDomain
import JAFNSevenRadius
open Filter Topology
namespace Q484.AddGauss
theorem jahNSeven_uniform_denominator {V I T : Type*} [Finite I]
    [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x)
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (eligible : I → T → Prop) (X : T → I → L) (Z : T → V → I → L)
    (C R c : ℝ) (hC : 0 ≤ C) (hR : 0 < R) (hc : 0 < c)
    (sep : ∀ i P, eligible i P → c ≤ ‖X P i‖)
    (bound : ∀ P j, ‖X P j‖ ≤ 1)
    (cross : ∀ i P, eligible i P → ∀ z, ‖z‖ ≤ R → ∀ j,
      ‖X P i * Z P z j - X P j * Z P z i‖ ≤ C * ‖z‖) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ s < min (min R 1 / 2) (c / (C+1)) ∧
      ∀ t : ℝ, t ≤ s →
      Set.BijOn g {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
      Set.BijOn e {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
      ∀ i P, eligible i P → ∀ x, ‖x‖ ≤ t → ∀ j, ‖Z P (e x) j‖ = 1 →
        Z P (e x) j ≠ 0 ∧ Z P (e x) i / Z P (e x) j ≠ 0 ∧
        c ≤ ‖Z P (e x) i / Z P (e x) j‖ ∧
        ‖(Z P (e x) i / Z P (e x) j)⁻¹‖ ≤ c⁻¹ := by
  obtain ⟨δ,hδ,hpos,hlt,hsmall⟩ :=
    n7_choose_multiple_radius C (min R 1) c hC (lt_min hR one_pos) hc
  obtain ⟨s,hs,hsr,hsδ,H⟩ :=
    jadNSeven_subball F g e r hr closed hg law iso he left right δ hpos
  refine ⟨s,hs,hsr,hsδ.trans_eq hδ,?_⟩
  intro t ht
  obtain ⟨gg,ee,_,_⟩ := H t ht
  refine ⟨gg,ee,?_⟩
  intro i P hp x hx j hj
  have hz : ‖e x‖ ≤ δ := (show ‖e x‖ ≤ t from ee.1 hx).trans (ht.trans hsδ.le)
  have hdiff := (cross i P hp (e x)
    (hz.trans (hlt.le.trans (min_le_left _ _))) j).trans_lt
      ((mul_le_mul_of_nonneg_left hz hC).trans_lt hsmall)
  refine jagNSeven_normalized_inv hc ?_ hj
  by_contra! h
  have hl : c ≤ ‖X P i * Z P (e x) j‖ := by
    rw [norm_mul,hj,mul_one]
    exact sep i P hp
  have hb : ‖X P j * Z P (e x) i‖ < c := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bound P j)).trans_lt h
  have hu := (IsUltrametricDist.norm_add_le_max
    (X P i * Z P (e x) j - X P j * Z P (e x) i) (X P j * Z P (e x) i)).trans_lt
      (max_lt hdiff hb)
  rw [sub_add_cancel] at hu
  exact (not_lt_of_ge hl) hu

end Q484.AddGauss
