import Q484.Scales.CoordinateSize
import Q484.Scales.Paper

namespace Q484.QuantTheta
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 1100000

theorem towerRegGrowth {m aux : ℕ → ℕ} (h : PaperScale m aux)
    (ρ : Type) [Fintype ρ] (l dim b d₀ w a : ℕ) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let d := ⌊(m j : ℝ) * R ^ (d₀+3)⌋₊
    let J := jetOrder (m j)
    let H₀ := 2 * ((m j : ℝ) * R ^ (d₀+3))
    ∀ B G₁ Z : ℝ, 0 ≤ B → B ≤ R^w → 0 ≤ G₁ → G₁ ≤ R^w → Z ≤ (m j : ℝ)*R^a →
    let deg := d + J*b
    let L := Real.log (Fintype.card (JetIndex l (J+1)) : ℝ) +
      (max 0 Z + B * (deg:ℝ) +
        Real.log (((deg:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))) +
        J * Real.log (max 1 (m j:ℝ)))
    let reg := (Z + H₀) + G₁ * deg + Real.log (J.factorial : ℝ) + L
    L ≤ (m j:ℝ)*R^(a+w+d₀+60) ∧ reg ≤ (m j:ℝ)*R^(a+w+d₀+60) := by
  let r := Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))
  have hu := (h.U_R 1 1 (a := 1) zero_lt_one).eventuallyLE
  have ht := smooth_top.comp h.m_top
  filter_upwards [hu, ht.eventually (eventually_ge_atTop 100),
    ht.eventually (eventually_ge_atTop (b:ℝ)), ht.eventually (eventually_ge_atTop (l:ℝ)),
    ht.eventually (eventually_ge_atTop (r:ℝ)), h.m_top.eventually (eventually_ge_atTop 2)]
    with j hu hr hb hl hr' hm
  intro R d J H₀ B G₁ Z hB hB' hG hG' hZ deg L reg
  change 100 ≤ R at hr
  change (b:ℝ) ≤ R at hb
  change (l:ℝ) ≤ R at hl
  change (r:ℝ) ≤ R at hr'
  let x := (m j : ℝ)
  have hm' : 2 ≤ x := by unfold x; exact_mod_cast hm
  have hx : 1 ≤ x := by linarith only [hm']
  have hx' : 0 < x := by linarith only [hm']
  have hR : 1 ≤ R := by linarith only [hr]
  have hR' : 0 < R := by linarith only [hr]
  have hlog : Real.log x ≤ R := by
    simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_pos (smoothR_pos _)] at hu
    have hu' : (auxU 1 (m j):ℝ) ≤ R := hu
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX : 1 ≤ X (m j) := (le_div_iff₀ hp).mpr (by simpa using Real.log_le_log (by norm_num) hm')
    have h1 : Real.log x ≤ X (m j) := by
      change Real.log x ≤ Real.log x / Real.log 2
      exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (Real.log_nonneg hx)
        (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
    exact h1.trans ((le_self_pow₀ hX (by decide : 10*1 ≠ 0)).trans ((Nat.le_ceil ((X (m j))^(10*1))).trans hu'))
  have hh : 1 ≤ x*R^40 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hR)
  have hj : (J:ℝ) ≤ x*R^41 := by
    have hc : (J:ℝ) < x*R^40+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show x*R^41 = x*R^40*R by ring]
    linarith only [hc, hh, mul_le_mul_of_nonneg_left (show 2 ≤ R by linarith only [hr]) (by positivity : 0 ≤ x*R^40)]
  have hjp : 0 < (J:ℝ) := lt_of_lt_of_le (by linarith only [hh] : 0 < x*R^40) (Nat.le_ceil _)
  have hjl : Real.log (J:ℝ) ≤ R^2 := by
    refine (Real.log_le_log hjp hj).trans ?_
    rw [Real.log_mul hx'.ne' (by positivity), Real.log_pow]
    norm_num
    nlinarith only [hr,hlog,Real.log_le_sub_one_of_pos hR']
  let t := a+w+d₀+49
  let M := x*R^t
  have mono (k : ℕ) (hk : k ≤ t) : x*R^k ≤ M :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hk) hx'.le
  have hM : 0 ≤ M := by unfold M; positivity
  have hz : Z ≤ M := hZ.trans (mono a (by unfold t; omega))
  have hdeg : (deg:ℝ) ≤ x*R^(d₀+43) := by
    simp only [deg,Nat.cast_add,Nat.cast_mul]
    have hd : (d:ℝ) ≤ x*R^(d₀+3) := Nat.floor_le (by positivity)
    have h1 := hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR
      (show d₀+3 ≤ d₀+42 by omega)) hx'.le)
    have h2 : (J:ℝ)*b ≤ x*R^(d₀+42) := by
      refine (mul_le_mul hj hb (Nat.cast_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hx'.le
    rw [show d₀+43 = d₀+42+1 by omega, pow_succ, ← mul_assoc]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (show 2 ≤ R by linarith only [hr]) (by positivity : 0 ≤ x*R^(d₀+42))]
  have hprod (u : ℝ) (hu : u ≤ R^w) : u * deg ≤ M := by
    refine (mul_le_mul hu hdeg (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← pow_add]
    exact mono _ (by unfold t; omega)
  have hcard : Real.log (Fintype.card (JetIndex l (J+1)) : ℝ) ≤ M := by
    by_cases hc : Fintype.card (JetIndex l (J+1)) = 0
    · simpa [hc] using hM
    have h1 := (Nat.cast_le (α := ℝ)).mpr (coordinate_jet_bound l (J+1))
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h1
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_pow]
    refine (mul_le_mul_of_nonneg_left (show Real.log ((J:ℝ)+1) ≤ J by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (J:ℝ)+1)]) (Nat.cast_nonneg l)).trans ?_
    refine (mul_le_mul hl hj hjp.le hR'.le).trans ?_
    rw [mul_comm R, mul_assoc, ← pow_succ]
    exact mono _ (by unfold t; omega)
  have hdlog : Real.log (((deg:ℝ)+1)^r) ≤ M := by
    rw [Real.log_pow]
    refine (mul_le_mul_of_nonneg_left (show Real.log ((deg:ℝ)+1) ≤ deg by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (deg:ℝ)+1)]) (Nat.cast_nonneg r)).trans ?_
    refine (mul_le_mul hr' hdeg (Nat.cast_nonneg _) hR'.le).trans ?_
    rw [mul_comm R, mul_assoc, ← pow_succ]
    exact mono _ (by unfold t; omega)
  have hjm : (J:ℝ) * Real.log (max 1 x) ≤ M := by
    rw [max_eq_right hx]
    refine (mul_le_mul_of_nonneg_left hlog hjp.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hj hR'.le).trans ?_
    rw [mul_assoc, ← pow_succ]
    exact mono _ (by unfold t; omega)
  have hfac : Real.log (J.factorial : ℝ) ≤ M := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow J)
    rw [Nat.cast_pow] at h1
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_pow]
    refine (mul_le_mul_of_nonneg_left hjl hjp.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ R^2)).trans ?_
    rw [mul_assoc, ← pow_add]
    exact mono _ (by unfold t; omega)
  have hL : L ≤ 5*M := by
    unfold L
    linarith only [hcard,max_le hM hz,hprod B hB',hdlog,hjm]
  have hreg : reg ≤ 10*M := by
    unfold reg H₀
    linarith only [hz,mono (d₀+3) (by unfold t; omega),hprod G₁ hG',hfac,hL]
  have hlast : 10*M ≤ x * R^(a+w+d₀+60) := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (show (10:ℝ) ≤ R by linarith only [hr]) hM).trans ?_
    unfold M
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by unfold t; omega)) hx'.le
  exact ⟨hL.trans ((by linarith only [hM] : 5*M ≤ 10*M).trans hlast),hreg.trans hlast⟩

#print axioms towerRegGrowth
end Q484.QuantTheta
