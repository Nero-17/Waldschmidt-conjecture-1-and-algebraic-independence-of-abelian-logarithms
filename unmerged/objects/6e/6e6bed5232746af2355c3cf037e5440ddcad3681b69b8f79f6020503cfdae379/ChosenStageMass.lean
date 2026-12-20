import Q484.HeightComplex.FamilyPoint

namespace Q484.Height
open Filter Q484.Scales Q484.Smooth Real
set_option maxHeartbeats 800000

theorem chosenStageMass (p n a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {cut D : ℕ} {P mass B C : ℝ},
    let R := smoothR m
    (m:ℝ) ≤ P → P * R^a ≤ (m:ℝ)^2 →
    (cut:ℝ) ≤ P*R^a → (D:ℝ) ≤ P*R^a →
    0 ≤ mass → mass ≤ Real.exp (P*R^a) →
    0 ≤ B → B ≤ (m:ℝ)^p → 0 ≤ C → C ≤ (m:ℝ)^p →
    ((cut:ℝ)+1)^n * (mass * 2^D * C^cut) * B^cut ≤ Real.exp (P*R^(a+4)) := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop n, family_point_poly 3,
    family_point_poly p, smooth_top.eventually (eventually_ge_atTop 3)] with m hm hn h3 hp hr
  intro cut D P mass B C R hP hsize hcut hd hm0 hmass hb hB hc hC
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hr3 : 3 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have pp : 0 < P := by linarith
  have hs : P ≤ P*R^a := le_mul_of_one_le_right pp.le (one_le_pow₀ hr1)
  have hw : (2:ℝ)^(R^2:ℝ) ≤ Real.exp (R^2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) (sq_nonneg R)]
  have hh : (cut:ℝ)+1 ≤ (m:ℝ)^3 := by
    have hh' := mul_le_mul_of_nonneg_left hm3 (sq_nonneg (m:ℝ))
    nlinarith
  have bound : ∀ {x : ℝ} {j : ℕ}, 0 ≤ x → x ≤ Real.exp (R^2) → (j:ℝ) ≤ P*R^a →
      x^j ≤ Real.exp (P*R^a*R^2) := by
    intro x j hx hx' hj
    refine (pow_le_pow_left₀ hx hx' j).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
  have hc1 := bound (by positivity : 0 ≤ (cut:ℝ)+1) (hh.trans (h3.trans hw))
    ((Nat.cast_le.mpr hn).trans (hP.trans hs))
  have hc2 := bound (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp (R^2), show 1 ≤ R^2 from one_le_pow₀ hr1]) hd
  have hc3 := bound hc (hC.trans (hp.trans hw)) hcut
  have hc4 := bound hb (hB.trans (hp.trans hw)) hcut
  refine le_trans (mul_le_mul (mul_le_mul hc1 (mul_le_mul (mul_le_mul hmass hc2
    (by positivity) (by positivity)) hc3 (by positivity) (by positivity))
    (by positivity) (by positivity)) hc4 (by positivity) (by positivity)) ?_
  simp only [← Real.exp_add, Real.exp_le_exp]
  rw [pow_add, ← mul_assoc]
  have hh1 : 9 ≤ R^2 := by nlinarith
  have hh2 : 4*R^2 + 1 ≤ R^4 := by nlinarith [sq_nonneg (R^2 - 5)]
  linarith [mul_le_mul_of_nonneg_left hh2 (by positivity : 0 ≤ P*R^a)]

end Q484.Height
