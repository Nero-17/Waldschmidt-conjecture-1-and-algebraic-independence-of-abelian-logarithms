import Q484.MovingCompare.PaperRegisters
import Q484.Smooth.RetentionBudget
import Q484.Scales.Dyadic

namespace Q484.MovingCompare
open Q484.Scales Q484.Smooth Filter Real
set_option maxHeartbeats 2200000

private theorem u5RealRetentionBound (N s H q : ℕ) (R : ℝ)
    (hH : 0 < H) (hr : 1 ≤ R) (hgrid : (2:ℝ)^s * R^20 ≤ N) :
    let A := H * (N / 2^s)^q
    let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
    0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  intro A loss
  let M := ⌊R^20⌋₊
  have hr20 : 1 ≤ R^20 := one_le_pow₀ hr
  have hm : 0 < M := Nat.floor_pos.mpr hr20
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hm)
  have hhalf : R^20 ≤ 2*(M:ℝ) := by
    have h : R^20 < (M:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hd : 0 < (2:ℕ)^s := by positivity
  have h : 2^s * M ≤ N := by
    have h' : (2:ℝ)^s * (M:ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hr20))
        (by positivity : (0:ℝ) ≤ 2^s)).trans hgrid
    exact_mod_cast h'
  have hn : 0 < N := (Nat.mul_pos hd hm).trans_le h
  have hq : 0 < N / 2^s := hm.trans_le ((Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm]))
  have hA : 0 < A := Nat.mul_pos hH (pow_pos hq _)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have lower : log ((2^s * (N / 2^s) : ℕ) : ℝ) ≤ log N :=
    log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hd hq)) (Nat.cast_le.mpr (Nat.mul_div_le N (2^s)))
  have upper : log N - log ((2^s * (N / 2^s) : ℕ) : ℝ) ≤ 2 / R^20 := by
    refine (retentionLossBound hd hm h).trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (zero_lt_one.trans_le hr20), one_mul]
    exact hhalf
  have eq : loss = (q:ℝ) * (log N - log ((2^s * (N / 2^s) : ℕ) : ℝ)) / log 2 := by
    unfold loss A logb
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hqp : (0:ℝ) < ↑(N / 2^s : ℕ) := Nat.cast_pos.mpr hq
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    field_simp
    <;> ring
  rw [eq]
  refine ⟨hA, div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lower)) hl.le, ?_⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper
    (Nat.cast_nonneg q)) hl.le).trans_eq ?_
  rw [← mul_div_assoc, div_div, mul_comm (q:ℝ)]

theorem u5_real_retention {m D : ℕ → ℕ} (scale : PaperScale m D)
    {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let N := (m i)^k
      let R := smoothR (m i)
      let s := gridS k (m i)
      let H := passiveSize (m i) d k
      let q := d^k * ⌈(X (m i))^3⌉₊^k
      let A := H * (N / 2^s)^q
      let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
      0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) := by
  filter_upwards [scale.grid_dyadic (show 0 < k by omega),
    eventual_paper_registers scale hd hk (show (0:ℝ) < 1 by norm_num),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i grid regs hr
  intro N R s H q
  apply u5RealRetentionBound N s H q R regs.2.2.2.1 hr
  simpa only [N, Nat.cast_pow] using grid.2

#print axioms u5_real_retention
end Q484.MovingCompare
