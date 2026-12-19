import Q484.ReceivingFull.MarkedError
namespace Q484.ReceivingFull
open Q484.Scales Filter
set_option maxHeartbeats 2800000

theorem marked_scales {m D : ℕ → ℕ} (h : PaperScale m D)
    {α : ℝ} (hα : 0 < α) {p : ℕ} [Fact p.Prime] (H : ℝ)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (d₀ : ℕ) :
    ∀ᶠ j in atTop,
    let P := precision α (m j) (D j)
    let R := smoothR (m j)
    let J := jetOrder (m j)
    let cut := ⌈42*P⌉₊
    J ≤ cut ∧ (cut:ℝ) ≤ P*R ∧
    (∀ b : ℝ, 1 ≤ b → 2*(cut+J)+cut+(cut+J*1) ≤ ⌊P*R^b⌋₊) ∧
    1 ≤ (p:ℝ)*(p:ℝ)⁻¹ ∧ 1 ≤ (p:ℝ) ∧
    ∀ {bits d : ℕ}, (bits:ℝ) ≤ (m j:ℝ)*R^(d₀+3) → (d:ℝ) ≤ (m j:ℝ)*R^(d₀+3) →
    let B := (2:ℝ)^bits * (max 1 H)^d / δ^J
    let ε := B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J
    let A := B * (p:ℝ)^J
    max (ε*(p:ℝ)^J) (A*((1/2:ℝ)^(cut+1)*(p:ℝ)^J)) ≤ (2:ℝ)^(-40*P) := by
  let c := Real.log 2 + Real.log (max 1 H) + -Real.log δ + 2 * Real.log p
  let C := max 1 (c / Real.log 2)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 1 ≤ C := le_max_left _ _
  have hc : c ≤ C * Real.log 2 := (div_le_iff₀ h₂).mp (le_max_right _ _)
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  filter_upwards [h.jet_order, h.absorb 1 (2*C) 0 ((d₀+3+40:ℕ):ℝ) (mul_pos (by norm_num : (0:ℝ)<2) hα),
      (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 180),
      h.m_top.eventually (eventually_ge_atTop 1)] with j hj hab hr hm
  intro P R J cut
  have hr' : 180 ≤ R := hr
  have hR : 1 ≤ R := by linarith only [hr']
  have hm' : 1 ≤ (m j:ℝ) := by exact_mod_cast hm
  let X := 2 * (m j:ℝ) * R^(d₀+3+40)
  have hb : (m j:ℝ)*R^(d₀+3) ≤ X := by
    exact mul_le_mul (by linarith only [hm'] : (m j:ℝ) ≤ 2*(m j:ℝ))
      (pow_le_pow_right₀ hR (by omega : d₀+3 ≤ d₀+3+40)) (by positivity) (by positivity)
  have hJ : (J:ℝ) ≤ X := hj.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR (by omega : 40 ≤ d₀+3+40)) (by positivity))
  have hx : 1 ≤ X := (one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hR)).trans hb
  have hXP : X*C ≤ P := by
    simp only [Real.rpow_zero,mul_one,Real.rpow_natCast] at hab
    calc
      X*C = (m j:ℝ) * (2*C*R^(d₀+3+40)) := by unfold X; ring
      _ ≤ P := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
  have hx₀ := zero_le_one.trans hx
  have hxp : X ≤ P := (le_mul_of_one_le_right hx₀ hC).trans hXP
  have hP := hx.trans hxp
  have hcut := marked_degree hP hr' (le_refl (1:ℝ)) (hJ.trans hxp)
  refine ⟨hcut.1,hcut.2.1,fun b h₁ => (marked_degree hP hr' h₁ (hJ.trans hxp)).2.2,
    (mul_inv_cancel₀ (zero_lt_one.trans_le hp).ne').ge,hp,?_⟩
  intro bits d hbits hdeg
  apply marked_error hp hd hd1 (hbits.trans hb) (hdeg.trans hb) hJ (zero_le_one.trans hP)
  calc
    X*c ≤ X*(C*Real.log 2) := mul_le_mul_of_nonneg_left hc hx₀
    _ = X*C*Real.log 2 := (mul_assoc _ _ _).symm
    _ ≤ P*Real.log 2 := mul_le_mul_of_nonneg_right hXP h₂.le

#print axioms marked_scales
end Q484.ReceivingFull
