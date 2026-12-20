import Q484.SingleCrystal.ChainFinalHeights
namespace Q484.JointCrystal
open Q484.Scales Filter
set_option maxHeartbeats 1000000

theorem manyNodeSamplePrice (e : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m^e
    ∀ P : ℕ, P = ⌈R^31⌉₊^2 →
      C * (1 + Real.log N + (P.choose 2 : ℝ)) + Real.log N ≤ R^132 ∧
      C * (1 + Real.log N + (P.choose 2 : ℝ)) ≤ R^132 := by
  filter_upwards [chainFinalHeights e 2 0 0 1 C C (C/3) hc hc (by positivity),
    eventually_ge_atTop (1:ℕ)] with m h hm
  intro R N P hp
  have g := (h P hp).2.2.2.2.1
  change (↑(1:ℕ):ℝ) * (C*(1+Real.log N)+3*(P.choose 2:ℝ)*(C/3)) ≤ R^132 - Real.log N at g
  rw [Nat.cast_one,one_mul] at g
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ N from pow_pos (show 0 < m from hm) e))
  constructor <;> linarith only [g,hl]
#print axioms manyNodeSamplePrice
end Q484.JointCrystal
