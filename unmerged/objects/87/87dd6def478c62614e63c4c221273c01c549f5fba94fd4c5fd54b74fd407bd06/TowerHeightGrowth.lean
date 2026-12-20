import Q484.MixedFull.TrueVectorJoint
import Q484.PositiveSection.LetterAbsorb
import Q484.Scales.Absorption

namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 4000000

private theorem wordBound (I : Type) [Fintype I] (l J d b : ℕ) (H G X R : ℝ)
    (hr : 1 ≤ R) (hx : 1 ≤ X) (hlog : Real.log X ≤ R^2)
    (hj : (J:ℝ) ≤ X) (hd : ((d+J*b:ℕ):ℝ)+1 ≤ X)
    (hh : 0 ≤ H) (hh' : H ≤ 2*X) (hg : 0 ≤ G) (hg' : G ≤ R)
    (hc : (Fintype.card I:ℝ) ≤ X)
    (hl : Real.log ((l:ℝ)+1) ≤ R)
    (ha : Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) ≤ R) :
    0 ≤ zeroWordHeight I l J d b H G ∧
    zeroWordHeight I l J d b H G + H ≤ 10 * (X*R^2) ∧
    0 ≤ Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ∧
    Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ≤ X*R^2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hr0 := zero_lt_one.trans_le hr
  have hr2 : R ≤ R^2 := by nlinarith
  have x2 : X ≤ X*R^2 := le_mul_of_one_le_right hx0.le (hr.trans hr2)
  have hJ : 1 ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hf : Real.log (J.factorial:ℝ) ≤ X*R^2 := by
    have h : (J.factorial:ℝ) ≤ X^J :=
      (show (J.factorial:ℝ) ≤ (J:ℝ)^J by exact_mod_cast Nat.factorial_le_pow J).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hj J)
    have h' := Real.log_le_log (zero_lt_one.trans_le hJ) h
    rw [Real.log_pow] at h'
    exact h'.trans (mul_le_mul hj hlog (Real.log_nonneg hx) hx0.le)
  have hl' : Real.log (((l:ℝ)+1)^J) ≤ X*R^2 := by
    rw [Real.log_pow]
    exact mul_le_mul hj (hl.trans hr2) (Real.log_nonneg (by simp)) hx0.le
  have hp : 1 ≤ ((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by simp))
  have hpoly (u : ℕ) (hu : (u:ℝ)+1 ≤ X) :
      Real.log (((u:ℝ)+1)^Fintype.card I) ≤ X*R^2 := by
    rw [Real.log_pow]
    exact mul_le_mul hc ((Real.log_le_log (by positivity) hu).trans hlog)
      (Real.log_nonneg (by simp)) hx0.le
  have hd' := hpoly d ((add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right d (J*b))) _).trans hd)
  have ha₁ := ha
  have hmain : (J:ℝ) * (G + Real.log ((((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) *
      (((d+J*b:ℕ):ℝ)+1))) ≤ 3*(X*R^2) := by
    rw [Real.log_mul (zero_lt_one.trans_le hp).ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (show G + (Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) + Real.log (((d+J*b:ℕ):ℝ)+1)) ≤ 3*R^2 by
      linarith only [hg',ha,(Real.log_le_log (by positivity) hd).trans hlog,hr2])
      (Nat.cast_nonneg J)).trans ?_
    exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*R^2)).trans (by apply le_of_eq; ring)
  refine ⟨?_,?_,Real.log_nonneg (one_le_pow₀ (by simp)),hpoly _ hd⟩
  · unfold zeroWordHeight
    exact add_nonneg (add_nonneg (add_nonneg
      (add_nonneg hh (Real.log_nonneg (one_le_pow₀ (by simp))))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hg
        (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hp (by simp))))))
      (Real.log_nonneg hJ)) (Real.log_nonneg (one_le_pow₀ (by simp)))
  · unfold zeroWordHeight
    linarith only [hh',x2,hd',hmain,hf,hl']

