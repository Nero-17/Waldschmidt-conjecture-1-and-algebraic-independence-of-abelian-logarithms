import Q484.HeightComplex.FamilyLaurent

namespace Q484.Height
open Q484.Scales Filter
set_option maxHeartbeats 2100000

theorem family_laurent_eventually {I : Type*} [Fintype I] (b N : ℕ)
    (S : I → Finset ℂ) (d₀ : I → ℕ) (a h₀ : I → ℝ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      let R := smoothR m
      let M := ⌈(m:ℝ)*R^(b+2)⌉₊
      let H := Real.exp ((m:ℝ)*R^(b+4))
      let G := (m:ℝ)*R^(b+6)
      (∀ i (X : ℝ), 0 ≤ X → X ≤ (2:ℝ)^((m:ℝ)*R^b) → 0 ≤ h₀ i →
        (FW.terms (S i) M).card * (X*h₀ i*(max 1 ((N:ℝ)*a i*d₀ i))^M) ≤ H) ∧
      (∀ y : ℝ, y ≤ (m:ℝ)*C →
        H^Fintype.card I * (((M:ℝ)+1)*(max 1 y)^M) +
          2/(2:ℝ)^familyBits m M ≤ Real.exp G) := by
  have hi : ∀ᶠ m : ℕ in atTop, ∀ i,
      ((S i).card:ℝ) ≤ smoothR m ∧ h₀ i ≤ smoothR m ∧
      (N:ℝ)*a i*d₀ i ≤ smoothR m := by
    apply Filter.eventually_all.mpr
    intro i
    exact (smooth_top.eventually (eventually_ge_atTop _)).and
      ((smooth_top.eventually (eventually_ge_atTop _)).and
        (smooth_top.eventually (eventually_ge_atTop _)))
  filter_upwards [hi, eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 10),
    smooth_top.eventually (eventually_ge_atTop (Fintype.card I : ℝ)),
    smooth_top.eventually (eventually_ge_atTop C),
    Q484.PositiveSection.letterLogSmooth] with m hi hm hr hn hc hl
  intro R M H G
  have hR : 10 ≤ R := hr
  have hr' : 1 ≤ R := by linarith
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ (m:ℝ)*R^b := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hr')
  have hM : (M:ℝ) ≤ 2*((m:ℝ)*R^b)*R^2 := by
    have he : (M:ℝ) < (m:ℝ)*R^(b+2)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_add] at he
    have hx' : 1 ≤ (m:ℝ)*R^b*R^2 :=
      one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hr')
    linarith only [he,hx']
  have hH : H = Real.exp ((m:ℝ)*R^b*R^4) := by unfold H; rw [pow_add, mul_assoc]
  have hG : G = (m:ℝ)*R^b*R^6 := by unfold G; rw [pow_add, mul_assoc]
  rw [hH,hG]
  constructor
  · intro i X hX hx' hh
    exact family_laurent_mass (S i) hx hR hM (hi i).1 hX hx' hh (hi i).2.1 (hi i).2.2
  · intro y hy
    apply family_laurent_exp _ hx hR hM hn
    have h₁ : (m:ℝ) ≤ Real.exp R := by
      simpa only [Real.exp_log (show 0 < (m:ℝ) by linarith)] using Real.exp_le_exp.mpr hl
    have h₂ : C ≤ Real.exp R := hc.trans (by
      change R ≤ Real.exp R
      linarith [Real.add_one_le_exp R])
    rw [two_mul, Real.exp_add]
    exact hy.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (m:ℝ))).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity)))

end Q484.Height
