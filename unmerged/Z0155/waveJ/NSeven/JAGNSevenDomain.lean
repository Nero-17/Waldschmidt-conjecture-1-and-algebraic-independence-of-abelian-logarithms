import JAFNSevenDomain
open Filter Topology
namespace Q484.AddGauss

theorem jagNSeven_normalized_inv {L : Type*} [NormedField L] {a b : L} {c : ℝ}
    (hc : 0 < c) (ha : c ≤ ‖a‖) (hb : ‖b‖ = 1) :
    b ≠ 0 ∧ a / b ≠ 0 ∧ c ≤ ‖a / b‖ ∧ ‖(a / b)⁻¹‖ ≤ c⁻¹ := by
  have hn : c ≤ ‖a / b‖ := by simpa only [norm_div,hb,div_one] using ha
  refine ⟨norm_pos_iff.mp (by rw [hb]; exact one_pos),
    norm_pos_iff.mp (hc.trans_le hn),hn,?_⟩
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hc hn

theorem jagNSeven_cross_inv_ball {V I T : Type*} [Finite I]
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
      ‖X P i * Z P z j - X P j * Z P z i‖ ≤ err i z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ s < δ ∧
      ∀ i P, eligible i P → ∀ x, ‖x‖ ≤ s → ∀ j, ‖Z P (e x) j‖ = 1 →
        Z P (e x) j ≠ 0 ∧ Z P (e x) i / Z P (e x) j ≠ 0 ∧
        c i ≤ ‖Z P (e x) i / Z P (e x) j‖ ∧
        ‖(Z P (e x) i / Z P (e x) j)⁻¹‖ ≤ (c i)⁻¹ := by
  obtain ⟨a,ha,har,H⟩ :=
    jafNSeven_cross_chart_ball F g e r hr closed hg law iso he left right
      eligible X Z c pos sep bound unit err small cross
  refine ⟨min a (δ / 2),lt_min ha (half_pos hδ),(min_le_left _ _).trans_lt har,
    (min_le_right _ _).trans_lt (half_lt_self hδ),?_⟩
  intro i P hp x hx j hj
  exact jagNSeven_normalized_inv (pos i)
    ((H _ (min_le_left a (δ / 2))).2.2.1 i P hp x hx).1 hj

end Q484.AddGauss
