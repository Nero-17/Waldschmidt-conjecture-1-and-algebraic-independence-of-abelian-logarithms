import Q484.AddChange.LetterEnvelope
import Q484.Local.BallPlaces
namespace Q484.JointCrystal
open Q484.AddChange Q484.Local
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def chainFiniteCost (N p e P M : ℕ) (H' H₀ G : ℝ) :=
  Real.log N + max (max (H' * (1 + Real.log N)) (e * Real.log p))
    (M * (H₀ * (1 + Real.log N) + 3 * (P.choose 2 : ℝ) * G))

def chainInfiniteCost (N r : ℕ) (H' : ℝ) :=
  max (H' * (1 + Real.log N)) (r * Real.log N)

theorem chainCostLower (N p e P M r : ℕ) (H' H₀ G : ℝ) (hN : 1 ≤ N) :
    let Hf := chainFiniteCost N p e P M H' H₀ G
    let Ha := chainInfiniteCost N r H'
    H'*(1+Real.log N)+Real.log N ≤ Hf ∧ (e:ℝ)*Real.log p ≤ Hf ∧
    M * (H₀*(1+Real.log N)+3*(P.choose 2:ℝ)*G) ≤ Hf - Real.log N ∧
    H'*(1+Real.log N) ≤ Ha ∧ (r:ℝ)*Real.log N ≤ Ha := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  simp only [chainFiniteCost, chainInfiniteCost, add_sub_cancel_left]
  rw [add_comm (_ * _)]
  exact ⟨add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) _,
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_left hlog),
    le_max_right _ _, le_max_left _ _, le_max_right _ _⟩

theorem chainBudgetRound {m exponent P M : ℕ} {R H A T : ℝ}
    (hm : 1 ≤ m) (hR : 4 ≤ R) (hP : P = ⌈R^31⌉₊^2) (hM : (M:ℝ) ≤ R)
    (hH : 0 ≤ H) (hA : A ≤ H) (hT : T ≤ m * R^(exponent+6))
    (hB : H ≤ m * R^(exponent+6)) :
    ∃ B₀ : ℕ, T + P * (M * H) ≤ B₀ * Real.log 2 ∧
      A / Real.log 2 ≤ m * R^(exponent+72) ∧
      (B₀:ℝ) ≤ m * R^(exponent+72) ∧ M * (2 * H / Real.log 2) ≤ m * R^(exponent+72) := by
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log 2 := by linarith
  have h1 : 1 ≤ R := by linarith
  have hpos : 0 < R := by linarith
  have hpc : (P:ℝ) ≤ R^63 := by
    rw [hP, Nat.cast_pow]
    have hc : (⌈R^31⌉₊:ℝ) ≤ 2*R^31 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by positivity), one_le_pow₀ h1 (n:=31)]
    calc
      _ ≤ (2*R^31)^2 := by gcongr
      _ = 4*R^62 := by ring
      _ ≤ R*R^62 := by gcongr
      _ = R^63 := by ring
  let U := (m:ℝ)*R^(exponent+6)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ h1)
  have hu0 : 0 ≤ U := by linarith
  let V := R^64 * U
  have huv : U ≤ V := le_mul_of_one_le_left hu0 (one_le_pow₀ h1)
  have hv : 0 ≤ V := hu0.trans huv
  have ht : T + P * (M * H) ≤ 2 * V := by
    have h : (P:ℝ) * (M * H) ≤ V := calc
      _ ≤ R^63 * (R * U) := by gcongr
      _ = V := by unfold V; ring
    linarith [show T ≤ U from hT]
  have he : 5 * V ≤ m * R^(exponent+72) := calc
    _ ≤ R^2 * V := by gcongr; nlinarith
    _ = _ := by unfold V U; rw [show exponent+72 = exponent+6+64+2 by omega, pow_add R (exponent+6+64) 2, pow_add R (exponent+6) 64]; ring
  have hmv : (M:ℝ)*H ≤ V := by
    unfold V
    exact mul_le_mul (hM.trans (le_self_pow₀ h1 (by decide : 64 ≠ 0))) hB hH (by positivity)
  refine ⟨⌈4*V⌉₊, ht.trans ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul (Nat.le_ceil (4*V)) hl (by norm_num) (by positivity)
    linarith
  · apply (div_le_iff₀ hp).mpr
    linarith [mul_le_mul he hl (by norm_num) (by positivity), show H ≤ U from hB]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*V by positivity)]
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith [mul_le_mul he hl (by norm_num) (by positivity)]
end
end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainBudgetRound


