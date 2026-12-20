import Q484.JointCrystal.ManyPairAtlasThreshold
namespace Q484.JointCrystal
open Q484.Scales Q484.Local Filter
theorem manyPairAtlasScale {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ)
    (k p e : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    ∀ᶠ i in atTop,
    let R := smoothR (seq i)
    let P := precision a (seq i) (Δ i)
    let B := P*R^b
    1 ≤ B ∧ 200+16*Real.log p ≤ R ∧ (auxU k (seq i):ℝ) ≤ B ∧ P ≤ B ∧
    B*R^2 = P*R^(b+2) ∧ B ≤ P*R^(b+2-1) ∧
    ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^e →
      ballThreshold F ≤ B := by
  filter_upwards [manyPairAtlasThreshold paper ha e,
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (max 1 (200+16*Real.log p))),
    paper.m_top.eventually (eventually_ge_atTop 1),paper.D_top.eventually (eventually_ge_atTop 1),
    (paper.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1 by norm_num)] with i ht hR hm hD hu
  intro R P B
  change max 1 (200+16*Real.log p) ≤ R at hR
  obtain ⟨hr,hr'⟩ := max_le_iff.mp hR
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm : 1 ≤ (seq i:ℝ))
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hu' : (auxU k (seq i):ℝ) ≤ R := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,one_mul,
      abs_of_pos (smoothR_pos _)] using hu
  have hpow := Real.rpow_le_rpow_of_exponent_le hr hb
  rw [Real.rpow_one] at hpow
  have hP : P ≤ B := le_mul_of_one_le_right (zero_le_one.trans hp) (hr.trans hpow)
  refine ⟨hp.trans hP,hr',hu'.trans (hpow.trans (le_mul_of_one_le_left
    (zero_le_one.trans (hr.trans hpow)) hp)),hP,?_,?_,fun F _ _ h => (ht F h).trans hP⟩
  · rw [Real.rpow_add (zero_lt_one.trans_le hr),Real.rpow_ofNat,← mul_assoc]
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
      (zero_le_one.trans hp)

#print axioms manyPairAtlasScale
end Q484.JointCrystal

