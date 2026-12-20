import Q484.Scales.CoordinateInitial
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2200000

theorem streamWideGap {m D : ℕ → ℕ} (h : PaperScale m D) (k p : ℕ)
    (a r δ power : ℝ) (hr : r+1 ≤ power) (hd : δ ≤ power) :
    ∀ᶠ i in atTop,
    let P := precision a (m i) (D i)
    let R := smoothR (m i)
    let tol := (2:ℝ)^(-3*P*R^power)
    ∀ {bits t : ℕ}, 1 ≤ t → (t:ℝ) ≤ P*R^r → bits ≤ auxU k (m i) →
      tol+tol ≤ (2:ℝ)^(-(P/2*R^δ) -
        (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(p:ℝ)+((t:ℝ)+t)*(p:ℝ))) := by
  filter_upwards [(h.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1/32 by norm_num),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (32*((p:ℝ)+1)))] with i hu hR
  intro P R tol bits t ht htop hb
  have hr₀ : 32*((p:ℝ)+1) ≤ R := hR
  have hr₁ : 1 ≤ R := by linarith
  have hrpos : 0 < R := by linarith
  have hp : 0 ≤ P := by unfold P precision; positivity
  rw [Real.rpow_one,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,
    abs_of_pos (smoothR_pos _)] at hu
  have hb' : (bits:ℝ) ≤ 1/32 * R := (Nat.cast_le.mpr hb).trans hu
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hd' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hd) hp
  have hbase : (t:ℝ)*R ≤ P*R^power := by
    refine (mul_le_mul_of_nonneg_right htop hrpos.le).trans ?_
    rw [mul_assoc,← Real.rpow_add_one hrpos.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hr) hp
  unfold tol
  rw [← two_mul,mul_comm 2 ((2:ℝ)^(-3*P*R^power)),← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [show 0 ≤ (t:ℝ)*p by positivity,le_mul_of_one_le_left hrpos.le ht',hd',hbase,hr₀,ht',hb',mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left hr₀ (Nat.cast_nonneg (α:=ℝ) t),Nat.cast_nonneg (α:=ℝ) p]
#print axioms streamWideGap
end Q484.SingleCrystal
