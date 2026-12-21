import Q484.JointCrystal.Entry75JinPrincipal

namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Scales Filter

theorem unifiedGuardMatrix {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (a : ℕ) :
    ∀ᶠ i in atTop,
      let m := seq i
      let R := smoothR m
      let W := (m:ℝ)*R^(a+a+1)
      ∀ (n dim : ℕ) (M A H B r : ℝ), 8 ≤ R → (n:ℝ) ≤ R^a →
        M ≤ R^a → A ≤ R^a → H ≤ R^a → ((a+a+1:ℕ):ℝ) ≤ r →
        dim ≤ 2^(auxU k m/2) → 1 ≤ B → B+1 ≤ 2^W →
        0 ≤ W ∧ Real.exp (m * (2 * M + A + H)) ^ n ≤ (2:ℝ)^W ∧
        (⌊W⌋₊:ℝ) ≤ W ∧ W ≤ (m:ℝ)*R^r ∧
        (gridM (auxU k m) ⌊W⌋₊:ℝ) ≤ W*R ∧
        (gridP (auxU k m) ⌊W⌋₊:ℝ) ≤ W*R := by
  filter_upwards [eventual_orbit_primary scale (by omega : 0 < k)
    (show 1 ≤ a+a+1 by omega)] with i h
  intro m R W n dim M A H B r hR hn hM hA hH hr hd hB hB'
  have hpos : 0 < R := by linarith
  have hw : 0 ≤ W := by unfold W; positivity
  have floor := Nat.floor_le hw
  obtain ⟨gm,gp,_⟩ := h hd floor hB hB'
  refine ⟨hw,?_,floor,?_,gm,gp⟩
  · rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
    have hlog : 4 ≤ Real.log 2 * R := by
      nlinarith [Real.log_two_gt_d9]
    calc
      _ ≤ (n:ℝ)*(m*(4*R^a)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith
      _ ≤ R^a*(m*(4*R^a)) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 4 * ((m:ℝ)*R^a*R^a) := by ring
      _ ≤ Real.log 2 * R * ((m:ℝ)*R^a*R^a) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by unfold W; rw [pow_succ,pow_add]; ring
  · unfold W
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hr

#print axioms unifiedGuardMatrix
end Q484.JointCrystal
