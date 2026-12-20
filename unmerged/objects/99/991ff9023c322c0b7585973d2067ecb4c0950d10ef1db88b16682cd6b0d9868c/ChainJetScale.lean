import Q484.PositiveSection.LetterAbsorb
namespace Q484.JointCrystal
open Q484.PositiveSection Q484.Scales Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem chainJetScale (k b t C e : ℕ) (A F : ℝ) (ha : 0 ≤ A) (hf : 0 ≤ F)
    (hk : k+65 ≤ t) (hb : b+7 ≤ t+1) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let M := ⌈(m:ℝ) * R^(t+1)⌉₊
    let d := C * (M+1)
    let J := m * ⌈R⌉₊^(k+65)
    let H := Real.log (max 1 (Real.exp (A*M) * Real.exp (F*m) + 2)) + (m:ℝ)*R^(b+7)
    let U := (m:ℝ)*R^(t+5)
    1 ≤ U ∧ (J:ℝ) ≤ U ∧ ((d+J*e:ℕ):ℝ) ≤ U ∧ 0 ≤ H ∧ H ≤ U ∧ Real.log (U+1) ≤ R^3 := by
  have ev (x : ℝ) := smooth_top.eventually (eventually_ge_atTop x)
  filter_upwards [ev 16,ev C,ev e,ev A,ev F,ev (t+5:ℕ),ev ((2:ℝ)^(k+65)),
    eventually_ge_atTop 1,letterLogSmooth] with m hr hc he ha' hf' ht h2 hm hlog
  intro R M d J H U
  have hr1 : 1 ≤ R := by exact le_trans (by norm_num : (1:ℝ) ≤ 16) hr
  change 16 ≤ R at hr
  have hr0 : 0 < R := by linarith
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  let V := (m:ℝ)*R^(t+1)
  have hv : (m:ℝ) ≤ V := le_mul_of_one_le_right hm0.le (one_le_pow₀ hr1)
  have hv1 := hm1.trans hv
  have hv0 : 0 ≤ V := by linarith
  have hM : (M:ℝ)+1 ≤ 3*V := by
    change (⌈V⌉₊:ℝ)+1 ≤ _
    linarith [Nat.ceil_lt_add_one hv0]
  have hJ : (J:ℝ) ≤ V := by
    unfold J V
    rw [Nat.cast_mul,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ hm0.le
    calc
      _ ≤ (2*R)^(k+65) := pow_le_pow_left₀ (by positivity)
        (by linarith [Nat.ceil_lt_add_one hr0.le]) _
      _ = (2:ℝ)^(k+65)*R^(k+65) := mul_pow _ _ _
      _ ≤ R*R^t := mul_le_mul h2 (pow_le_pow_right₀ hr1 hk) (by positivity) hr0.le
      _ = _ := by rw [pow_succ,mul_comm]
  have hvR := le_mul_of_one_le_left hv0 hr1
  have hu : 8*(R*V) ≤ U := calc
    _ ≤ R^3*(R*V) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show 8 ≤ R by linarith).trans (le_self_pow₀ hr1 (by decide))
    _ = U := by unfold U V; rw [show t+5 = t+1+4 by omega,pow_add R (t+1) 4]; ring
  have hvu : V ≤ U := by linarith
  refine ⟨hv1.trans hvu,hJ.trans hvu,?_,add_nonneg (Real.log_nonneg (le_max_left _ _))
    (by positivity),?_,?_⟩
  · unfold d
    push_cast
    have hp := mul_le_mul hc hM (by positivity) hr0.le
    have hq := mul_le_mul hJ he (Nat.cast_nonneg e) hv0
    change (C:ℝ)*((M:ℝ)+1) ≤ R*(3*V) at hp
    change (J:ℝ)*e ≤ V*R at hq
    linarith
  · have h1 : 1 ≤ Real.exp (A*M+F*m) := Real.one_le_exp (by positivity)
    have hL : Real.log (max 1 (Real.exp (A*M)*Real.exp (F*m)+2)) ≤ A*M+F*m+2 := by
      rw [← Real.exp_add, max_eq_right (by linarith : 1 ≤ Real.exp (A*M+F*m)+2),
        Real.log_le_iff_le_exp (by positivity),Real.exp_add (A*M+F*m) 2]
      nlinarith [Real.add_one_le_exp 2]
    have hA : A*M ≤ R*(3*V) := mul_le_mul ha' (by linarith) (by positivity) hr0.le
    have hF : F*m ≤ R*V := mul_le_mul hf' hv hm0.le hr0.le
    have hB : (m:ℝ)*R^(b+7) ≤ V := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hb) hm0.le
    unfold H
    linarith
  · have hu1 := hv1.trans hvu
    have hu0 : 0 < U := by linarith
    have hlogR : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hr0]
    have hpow : ((t+5:ℕ):ℝ)*Real.log R ≤ R*R :=
      mul_le_mul ht hlogR (Real.log_nonneg hr1) hr0.le
    change Real.log m ≤ R at hlog
    refine (Real.log_le_log (by positivity : 0 < U+1) (by linarith : U+1 ≤ 2*U)).trans ?_
    rw [Real.log_mul (by norm_num) hu0.ne']
    unfold U
    rw [Real.log_mul hm0.ne' (by positivity), Real.log_pow]
    nlinarith [Real.log_two_lt_d9,mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
#print axioms chainJetScale
end Q484.JointCrystal
