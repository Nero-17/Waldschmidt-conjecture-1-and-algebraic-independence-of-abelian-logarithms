import Q484.Local.SynchronousSample
import Q484.Main.WordFieldSize
namespace Q484.HeightGrid
open Q484.Local
theorem chosen_sample_fee {F X : Type} [Field F] [NumberField F] [AddCommGroup X] [Fintype X] [DecidableEq X]
    (S : Finset X) (R W height : ℝ) (hr : 2 ≤ R) (hw : 1 ≤ W)
    (hs : S.card = ⌈R^31⌉₊^2)
    (hf : ballThreshold F / Real.log 2 ≤ W)
    (hh : height ≤ W * Real.log 2) :
    R^31 ≤ (⌈R^31⌉₊ : ℝ) ∧ (S.card : ℝ) ≤ R^64 ∧
    ∃ B : ℕ, ballThreshold F + S.card * height ≤ B * Real.log 2 ∧
      (B:ℝ) ≤ W * R^66 := by
  have hr' : 1 ≤ R := by linarith
  have hw' : 0 ≤ W := by linarith
  have hr₂ : 4 ≤ R^2 := by nlinarith
  obtain ⟨hl,hu⟩ := synchronousSampleSize R hr' S hs
  have hcard : (S.card:ℝ) ≤ R^64 := by
    refine hu.trans ?_
    rw [show 64 = 2 + 62 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right hr₂ (by positivity)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hl,hcard,⌈W + S.card * W⌉₊,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog.le)
    rw [add_mul,mul_assoc]
    exact add_le_add ((div_le_iff₀ hlog).mp hf) (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  · have hc := (Nat.ceil_lt_add_one (show 0 ≤ W + S.card * W by positivity)).le
    have hw₁ := le_mul_of_one_le_right hw' (one_le_pow₀ (n:=64) hr')
    have hw₂ := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ W * R^64 by positivity)
    rw [show 66 = 64+2 by decide,pow_add,← mul_assoc]
    nlinarith only [hc,hw₁,hw₂,hw,mul_le_mul_of_nonneg_right hcard hw']
#print axioms chosen_sample_fee
end Q484.HeightGrid
