import Q484.JointCrystal.ManyDyadicBits
import Q484.CompareFull.PrincipalCondition
namespace Q484.JointCrystal
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 1800000

theorem manyPairCommonCost {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {c C : ℝ} (hc : 1 ≤ c) (hC : c+1 ≤ C) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let W := (m:ℝ)*R
    let logCost := (m:ℝ)*R^(c+1)
    0 ≤ W ∧ W ≤ (m:ℝ)*R^C ∧ logCost ≤ (m:ℝ)*R^C ∧
    ∀ arch cost : ℝ, arch ≤ (m:ℝ)*R^c → cost ≤ (m:ℝ)*R^c →
      ((k*(3*2^k):ℕ):ℝ)*((k:ℝ)*cost) ≤ logCost*Real.log 2 ∧
      ((k*(3*2^k):ℕ):ℝ)*((auxU k m:ℝ)+(k:ℝ)*((auxU k m:ℝ)+arch+1)+1) ≤ logCost := by
  let D := ((k*(3*2^k):ℕ):ℝ)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [paper.grid_scales (by omega : 0 < k),paper.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (D*k/Real.log 2)),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (D*(2+3*k)))] with i grid hm hd he
  intro m R W logCost
  obtain ⟨hu,_,hr,_,_,_,hup⟩ := grid
  rw [gridY_cube] at hr hup
  have hR : 1 ≤ R := hr
  have hr₀ := zero_lt_one.trans_le hR
  have hu₁ : 1 ≤ (auxU k m:ℝ) := by exact_mod_cast (by omega : 1 ≤ auxU k (seq i))
  have huR : (auxU k m:ℝ) ≤ R := by
    simpa only [pow_one] using (pow_le_pow_right₀ hu₁ (by decide : 1 ≤ 1203)).trans hup
  let B := (m:ℝ)*R^c
  have hrB : R ≤ B := by
    have hpow : R ≤ R^c := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hc
    exact hpow.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm : (1:ℝ) ≤ m))
  have hb := hR.trans hrB
  have hb₀ := zero_le_one.trans hb
  have hlog : logCost = B*R := by unfold logCost B; rw [Real.rpow_add_one hr₀.ne',mul_assoc]
  have top := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hC) (Nat.cast_nonneg m)
  refine ⟨by unfold W; positivity,?_,top,?_⟩
  · have h : R ≤ R^C := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR (show (1:ℝ) ≤ C by linarith)
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)
  intro arch cost ha hcost
  have ub := huR.trans hrB
  have hn : 0 ≤ D := Nat.cast_nonneg _
  rw [hlog]
  constructor
  · have h := (div_le_iff₀ h₂).mp hd
    calc
      _ ≤ D*((k:ℝ)*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg k)) hn
      _ = B*(D*k) := by ring
      _ ≤ B*(R*Real.log 2) := mul_le_mul_of_nonneg_left h hb₀
      _ = _ := by ring
  · calc
      _ ≤ D*(B+(k:ℝ)*(B+B+B)+B) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add ub (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add ub ha) hb) (Nat.cast_nonneg k))) hb) hn
      _ = B*(D*(2+3*k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hb₀
#print axioms manyPairCommonCost
end Q484.JointCrystal
