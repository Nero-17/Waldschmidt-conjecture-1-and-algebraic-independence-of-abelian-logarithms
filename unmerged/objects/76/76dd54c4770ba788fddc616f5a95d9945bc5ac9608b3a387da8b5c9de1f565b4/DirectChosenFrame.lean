import Q484.SignedFull.DirectChosenScale
import Q484.Scales.CriterionBudget

namespace Q484.Signed.Direct
open Q484.Scales Filter Real

theorem chosen_frame_budget {seq Δ : ℕ → ℕ} (h : PaperScale seq Δ)
    {k : ℕ} (hk : 0 < k) {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (D fixed frame r : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let ρ := smoothR m
    let u := (auxU k m : ℝ)
    let t := (auxU k m)^100
    let P := (m:ℝ)*(Δ i:ℝ)^e
    let gain := P*ρ^(b+4)
    let J := 2*(P*ρ^b)*ρ
    let A := 4*(P*ρ^b)*ρ^2
    let j := 8*(P*ρ^b)*ρ^3
    ∀ (d jet : ℕ), t*d+1 ≤ m^D → (jet:ℝ) ≤ P*ρ^b →
    ((t*d+1:ℕ):ℝ) ≤ (2:ℝ)^u ∧
    P*ρ^b + u*((0+jet:ℕ):ℝ) ≤ J ∧
    1 + max 0 (J + (ρ + u * fixed)) ≤ A ∧
    J + (ρ + (ρ + u * frame)) * ((2*r : ℕ) : ℝ) ≤ j ∧
    3 * ((t:ℝ) * (u+A)) ≤ 2 * (gain * ρ ^ ((1:ℝ)-1)) ∧
    j ≤ 2 * (gain * ρ ^ ((1:ℝ)-1)) := by
  have hs := smooth_top.comp h.m_top
  filter_upwards [h.m_top.eventually (grid_size hk D), h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1), hs.eventually (eventually_ge_atTop 8),
    hs.eventually (eventually_ge_atTop (fixed:ℝ)), hs.eventually (eventually_ge_atTop (frame:ℝ)),
    hs.eventually (eventually_ge_atTop (r:ℝ)), (h.U_R k ((100:ℕ):ℝ) zero_lt_one).def zero_lt_one,
    (h.U_R k 1 zero_lt_one).def zero_lt_one] with i hd hm hD hr hf hfr hrank ht hu
  intro m ρ u t P gain J A j d jet hl hj
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hm)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hD) he)
  rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at ht
  rw [Real.rpow_one, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at hu
  refine ⟨?_,chosen_frame_scale hP hr hb le_rfl hj le_rfl hu le_rfl le_rfl hf hfr hrank hu
    (Nat.cast_nonneg t) (by simpa only [t,Nat.cast_pow] using ht)⟩
  unfold u
  rw [Real.rpow_natCast]
  exact_mod_cast hl.trans hd

#print axioms chosen_frame_budget
end Q484.Signed.Direct
