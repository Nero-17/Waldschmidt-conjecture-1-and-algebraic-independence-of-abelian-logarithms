import Q484.CompareFull.ReceiveLogCard
namespace Q484.CrystalFull
open Q484.CompareFull Q484.Scales Q484.Smooth Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 2000000

theorem many_arithmetic_register_delta {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d d₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) {T : ℝ} (ht : T ≤ d₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let R := smoothR m
    let P := precision (exponent d k) m (D i)
    let δ := (1/2:ℝ)^(⌈P*R^((d₀+1:ℕ):ℝ)⌉₊/8)
    ∀ [NeZero (m^k)],
    (Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) : ℝ)*δ ≤
      (2:ℝ)^(-(P*R^T)) := by
  filter_upwards [receiveLogCard scale hk hdim,scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 64)] with i card hm hd hr
  intro m R P δ nz
  let G := Multiplicative (Fin d → ZMod (m^k))
  let n := Fintype.card (JetIndex d (jetOrder m) × G)
  have hlog : Real.log (n:ℝ) ≤ P := card (G:=G) (fun _ => Multiplicative.toAdd)
    (fun _ => Multiplicative.toAdd.bijective)
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hd) (by unfold exponent; positivity))
  have hp : 0 ≤ P := zero_le_one.trans hP
  have hn : (n:ℝ) ≤ (2:ℝ)^(2*P) := by
    by_cases h : n = 0
    · rw [h,Nat.cast_zero]; positivity
    rw [← Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (by positivity),Real.log_rpow (by norm_num)]
    nlinarith [Real.log_two_gt_d9]
  change 64 ≤ R at hr
  have hR : 1 ≤ R := by linarith
  let b := ⌈P*R^((d₀+1:ℕ):ℝ)⌉₊
  have h1 : P ≤ P*R^d₀ := le_mul_of_one_le_right hp (one_le_pow₀ hR)
  have h2 : P*R^T ≤ P*R^d₀ := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR ht) hp
  have h3 : 64*(P*R^d₀) ≤ (b:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.rpow_natCast,pow_succ,← mul_assoc P _ R,mul_comm 64]
    exact mul_le_mul_of_nonneg_left hr (hp.trans h1)
  have h4 : (b:ℝ) ≤ 8*((b/8:ℕ):ℝ)+7 := by exact_mod_cast (show b ≤ 8*(b/8)+7 by omega)
  refine (mul_le_mul_of_nonneg_right hn (by unfold δ; positivity : 0 ≤ δ)).trans ?_
  change (2:ℝ)^(2*P)*(1/2:ℝ)^(b/8) ≤ _
  rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

#print axioms many_arithmetic_register_delta
end Q484.CrystalFull
