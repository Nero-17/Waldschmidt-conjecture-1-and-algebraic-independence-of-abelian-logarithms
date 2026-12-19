import Q484.Quant.WordTail
import Q484.Smooth.SliceDimension
namespace Q484.HeightGrid
open Q484.Tensor Q484.Quant Q484.Criterion Q484.Smooth Q484.Scales Filter Real
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem physicalMassTail {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let r := (m i)^14
    let entry := (2:ℝ)^((m i)^13)
    ∀ (rows count : ℝ) (d : ℕ), 0 ≤ rows → rows ≤ (2:ℝ)^(U^110) →
      0 ≤ count → count ≤ (2:ℝ)^(U^110) → d ≤ U^110 →
      rows * (2 * (count * ((d:ℝ) * (2 / (2:ℝ)^r) * entry^d))) +
      rows * (2 * (count * (2 * (2 * (r:ℝ) + 1))^d) / (2:ℝ)^(m i)) ≤
        (2:ℝ)^(-((U:ℝ)^400)) := by
  have hU := ((h.U_R k ((400:ℕ):ℝ) zero_lt_one).trans
    (h.R_D 1 zero_lt_one)).trans (h.D_m 1 zero_lt_one)
  filter_upwards [hU.def (show (0:ℝ) < 1/8 by norm_num),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8),
    h.m_top.eventually (grid_size hk 14)] with i hs hu hg
  intro U r entry rows count d hrows hr hcount hc hd
  have hu' : 8 ≤ U := hu
  have h1 : 1 ≤ U := by omega
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (auxU k (m i):ℝ)^400), Nat.abs_cast] at hs
  have hm : 8 * U^400 ≤ m i := by
    have hh : 8 * (auxU k (m i):ℝ)^400 ≤ m i := by linarith only [hs]
    exact_mod_cast hh
  have hh : U^110 ≤ U^400 := Nat.pow_le_pow_right h1 (by decide)
  have hp : 1 ≤ U^400 := one_le_pow₀ h1
  have hd' : (d:ℝ) ≤ (2:ℝ)^(U^110) := by exact_mod_cast hd.trans (Nat.lt_two_pow_self (n := U^110)).le
  have hl : rows * (2 * (count * ((d:ℝ) * (2 / (2:ℝ)^r) * entry^d))) ≤ 1 / (2:ℝ)^(U^400+1) := by
    have hm' : 1 ≤ m i := by omega
    have hc' : U^110+U^110+U^110+2+(m i)^13*d+(U^400+1) ≤ r := by
      have ht := Nat.mul_le_mul_left ((m i)^13) hm
      have hb := Nat.mul_le_mul_left ((m i)^13) (hd.trans hh)
      have hm₁ : U^400 ≤ (m i)^13*U^400 := le_mul_of_one_le_left (by omega) (one_le_pow₀ hm')
      unfold r
      rw [pow_succ (m i) 13]
      rw [show (m i)^13*(8*U^400) = 8*((m i)^13*U^400) by ring] at ht
      omega
    unfold entry
    calc
      _ ≤ (2:ℝ)^(U^110) * (2 * ((2:ℝ)^(U^110) * ((2:ℝ)^(U^110) * (2 / (2:ℝ)^r) * ((2:ℝ)^((m i)^13))^d))) := by
        gcongr
      _ = (2:ℝ)^(U^110+U^110+U^110+2+(m i)^13*d) / (2:ℝ)^r := by
        simp only [pow_add,pow_mul]
        ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hc'
  have hcost : U^110+(U+3)*d ≤ U^400 := by
    have h₂ : U+4 ≤ U^2 := by nlinarith only [hu']
    calc
      _ ≤ U^110+(U+3)*U^110 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
      _ = U^110*(U+4) := by ring
      _ ≤ U^110*U^2 := Nat.mul_le_mul_left _ h₂
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right h1 (by decide)
  have hbase : 2*(2*(r:ℝ)+1) ≤ (2:ℝ)^(U+3) := by
    have hrg : (r:ℝ) ≤ (2:ℝ)^U := by exact_mod_cast (show r ≤ 2^U from hg)
    rw [pow_add]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := U)]
  have hmc : count*(2*(2*(r:ℝ)+1))^d ≤ (2:ℝ)^(U^400) := by
    calc
      _ ≤ (2:ℝ)^(U^110)*((2:ℝ)^(U+3))^d := by gcongr
      _ ≤ _ := by rw [← pow_mul,← pow_add]; exact pow_le_pow_right₀ (by norm_num) hcost
  conv_rhs => rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Nat.cast_pow,Real.rpow_natCast,← one_div]
  exact criterion_paired_tail hrows (hr.trans (pow_le_pow_right₀ (by norm_num) hh)) hmc hl (by omega)

end Q484.HeightGrid
