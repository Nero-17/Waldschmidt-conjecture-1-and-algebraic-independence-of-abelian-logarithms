import Q484.SignedFull.DirectGainBudget
import Q484.SignedFull.EtaActualScale

namespace Q484.Signed.Direct
open Q484.Scales Filter Real

theorem gain_absorb {P ρ c : ℝ} (hP : 1 ≤ P) (hr : 8 ≤ ρ) (hc : 0 ≤ c)
    {field den q e x y u H t slots tail : ℝ}
    (hf : field ≤ P*ρ^c) (hd : den ≤ P*ρ^c) (hq : q ≤ P*ρ^c)
    (he : e ≤ P*ρ^c) (hx : x ≤ P*ρ^c) (hy : y ≤ P*ρ^c)
    (hu : u ≤ P*ρ^c) (hH : H ≤ P*ρ^c) (ht : 0 ≤ t) (ht' : t ≤ ρ)
    (hs : slots ≤ P*ρ^c) (htail : tail ≤ P*ρ^c) :
    let gain := P*ρ^(c+2)
    let charge := 3*(P*ρ^c)
    field ≤ charge/3 ∧ den ≤ charge/3 ∧ q ≤ charge/3 ∧
    gridGain charge (e+((x+y)*t/2+H*t)) slots tail ≤ gain ∧
    e+((x+y)*t/2+(u-2*(gain*ρ^(5:ℝ))+(H+1)*t)) ≤ -(gain*ρ^(5:ℝ))+2*gain := by
  intro gain charge
  have hr₀ : 0 < ρ := by linarith
  have h₁ : 1 ≤ P*ρ^c := one_le_mul_of_one_le_of_one_le hP (Real.one_le_rpow (by linarith) hc)
  have hp₀ := zero_le_one.trans h₁
  have h₂ : 8*(P*ρ^c) ≤ P*ρ^c*ρ := by nlinarith only [mul_le_mul_of_nonneg_left hr hp₀]
  have h₃ : 8*(P*ρ^c*ρ) ≤ gain := by
    unfold gain
    rw [Real.rpow_add hr₀, show ρ^(2:ℝ) = ρ^2 by simpa using Real.rpow_natCast ρ 2]
    nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hp₀ hr₀.le)]
  have hxt := (mul_le_mul_of_nonneg_right hx ht).trans (mul_le_mul_of_nonneg_left ht' hp₀)
  have hyt := (mul_le_mul_of_nonneg_right hy ht).trans (mul_le_mul_of_nonneg_left ht' hp₀)
  have hHt := (mul_le_mul_of_nonneg_right hH ht).trans (mul_le_mul_of_nonneg_left ht' hp₀)
  have ht₁ : t ≤ P*ρ^c*ρ := ht'.trans (le_mul_of_one_le_left hr₀.le h₁)
  have hg : 0 ≤ gain := by linarith
  have h₅ := mul_nonneg hg (Real.rpow_pos_of_pos hr₀ (5:ℝ)).le
  unfold charge gridGain
  refine ⟨by linarith,by linarith,by linarith,max_le ?_ (max_le ?_ (max_le ?_ ?_)),?_⟩ <;> linarith

#print axioms gain_absorb
theorem chosen_gain_budget {P ρ c rank : ℝ} (hrank : rank ≤ ρ) (hP : 1 ≤ P) (hr : 8 ≤ ρ) (hc : 0 ≤ c)
    {field den q e x y u H t slots tail : ℝ}
    (hf : field ≤ P*ρ^c) (hd : den ≤ P*ρ^c) (hq : q ≤ P*ρ^c)
    (he : e ≤ P*ρ^c) (hx : x ≤ P*ρ^c) (hy : y ≤ P*ρ^c)
    (hu : u ≤ P*ρ^c) (hH : H ≤ P*ρ^c) (ht : 0 ≤ t) (ht' : t ≤ ρ)
    (hs : slots ≤ P*ρ^c) (htail : tail ≤ P*ρ^c) :
    let gain := P*ρ^(c+2)
    let charge := 3*(P*ρ^c)
    0 < gain ∧ 2 ≤ ρ ∧ ρ ^ (-(1:ℝ)) * rank < 2 ∧
    charge ≤ gain * ρ ^ ((1:ℝ)-1) ∧
    field ≤ charge/3 ∧ den ≤ charge/3 ∧ q ≤ charge/3 ∧
    e+((x+y)*t/2+H*t) ≤ gain * ρ ^ ((1:ℝ)-1) ∧
    e+((x+y)*t/2+(u-2*(gain*ρ^(5:ℝ))+(H+1)*t)) ≤ -(gain*ρ^(5:ℝ))+2*gain*ρ^((1:ℝ)-1) ∧
    -(gain * ρ ^ (1:ℝ)) + gain * ρ ^ ((1:ℝ)-1) + slots + 1 ≤ -tail ∧
    -(gain * ρ ^ (5:ℝ)) + gain * ρ ^ ((1:ℝ)+1+2) + 2 * gain * ρ ^ ((1:ℝ)-1)
      + slots + 1 ≤ -tail := by
  intro gain charge
  obtain ⟨hfield,hden,hq',hg,hpaid⟩ := gain_absorb hP hr hc hf hd hq he hx hy hu hH ht ht' hs htail
  obtain ⟨hpos,hr',hb,hcharge,hbad,hfirst,hsecond⟩ := gridGain_budget hr hrank _ _ _ _ _ hg
  exact ⟨hpos,hr',hb,hcharge,hfield,hden,hq',hbad,by simpa using hpaid,hfirst,hsecond⟩

#print axioms chosen_gain_budget
end Q484.Signed.Direct

