import Q484.SignedFull.DirectGainScale

namespace Q484.Signed.Direct
open Real
set_option maxHeartbeats 1500000

theorem chosen_frame_scale {P ρ b p c ℓ q c₁ u t : ℝ} {jet fixed frame r : ℕ}
    (hP : 1 ≤ P) (hr : 8 ≤ ρ) (hb : 0 ≤ b)
    (hp : p ≤ P*ρ^b) (hjet : (jet:ℝ) ≤ P*ρ^b)
    (hc : c ≤ ρ) (hl : ℓ ≤ ρ) (hq : q ≤ ρ) (hc₁ : c₁ ≤ ρ)
    (hf : (fixed:ℝ) ≤ ρ) (hfr : (frame:ℝ) ≤ ρ) (hrank : (r:ℝ) ≤ ρ)
    (hu : u ≤ ρ) (ht : 0 ≤ t) (ht' : t ≤ ρ) :
    let J := 2*(P*ρ^b)*ρ
    let A := 4*(P*ρ^b)*ρ^2
    let j := 8*(P*ρ^b)*ρ^3
    let gain := P*ρ^(b+4)
    p + ℓ*((0+jet:ℕ):ℝ) ≤ J ∧
    1 + max 0 (J + (c + ℓ * fixed)) ≤ A ∧
    J + (c₁ + (q + ℓ * frame)) * ((2*r : ℕ) : ℝ) ≤ j ∧
    3 * (t * (u+A)) ≤ 2 * (gain * ρ ^ ((1:ℝ)-1)) ∧
    j ≤ 2 * (gain * ρ ^ ((1:ℝ)-1)) := by
  intro J A j gain
  let W := P*ρ^b
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hP (one_le_rpow (by linarith) hb)
  have h₁ : 1 ≤ ρ := by linarith
  have h₀ : 0 < ρ := by linarith
  have w1 : ρ ≤ W*ρ := le_mul_of_one_le_left h₀.le hw
  have w2 : ρ^2 ≤ W*ρ^2 := le_mul_of_one_le_left (by positivity) hw
  have w3 : ρ^3 ≤ W*ρ^3 := le_mul_of_one_le_left (by positivity) hw
  have s1 : W ≤ W*ρ := le_mul_of_one_le_right (by linarith) h₁
  have s2 : W*ρ ≤ W*ρ^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have s2' : 8*(W*ρ) ≤ W*ρ^2 := by nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ W*ρ by positivity)]
  have s3 : W*ρ^2 ≤ W*ρ^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by linarith)
  have s4 : 8*(W*ρ^3) ≤ W*ρ^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ W*ρ^3 by positivity)]
  have lj := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg jet)).trans (mul_le_mul_of_nonneg_left hjet h₀.le)
  have lf := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg fixed)).trans (mul_le_mul_of_nonneg_left hf h₀.le)
  have lr := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg frame)).trans (mul_le_mul_of_nonneg_left hfr h₀.le)
  have ha : c₁ + (q + ℓ * frame) ≤ 3 * ρ^2 := by nlinarith
  have hprod := (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (2*r))).trans
    (mul_le_mul_of_nonneg_left (show ((2*r:ℕ):ℝ) ≤ 2*ρ by push_cast; linarith) (by positivity))
  have hga : gain = W*ρ^4 := by
    unfold gain W
    rw [Real.rpow_add h₀, mul_assoc,show ρ^(4:ℝ) = ρ^4 by simpa using Real.rpow_natCast ρ 4]
  change p ≤ W at hp
  change ℓ * (jet:ℝ) ≤ ρ*W at lj
  have htA : t*(u+A) ≤ ρ*(ρ+4*W*ρ^2) :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hu A) ht).trans
      (mul_le_mul_of_nonneg_right ht' (by unfold A; positivity))
  rw [hga,sub_self,Real.rpow_zero,mul_one,Nat.zero_add]
  change p + ℓ*(jet:ℝ) ≤ 2*W*ρ ∧ 1 + max 0 (2*W*ρ + (c+ℓ*fixed)) ≤ 4*W*ρ^2 ∧
    2*W*ρ + (c₁ + (q+ℓ*frame))*((2*r:ℕ):ℝ) ≤ 8*W*ρ^3 ∧
    3*(t*(u+A)) ≤ 2*(W*ρ^4) ∧ 8*W*ρ^3 ≤ 2*(W*ρ^4)
  refine ⟨by linarith,?_,by linarith,by linarith,by linarith⟩
  rcases le_total 0 (2*W*ρ + (c+ℓ*fixed)) with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

#print axioms chosen_frame_scale
end Q484.Signed.Direct

