import Q484.PositiveSection.ZeroWordPresentation
namespace Q484.JointCrystal
open Q484.PositiveSection
set_option maxHeartbeats 2000000
theorem chainJetWord (I : Type) [Fintype I] (l J d e : ℕ) (H G U R : ℝ)
    (hr : 16 ≤ R) (hu : 1 ≤ U) (hj : (J:ℝ) ≤ U) (hd : ((d+J*e:ℕ):ℝ) ≤ U)
    (hH : 0 ≤ H) (hH' : H ≤ U) (hg : 0 ≤ G) (hg' : G ≤ R)
    (hc : (Fintype.card I:ℝ) ≤ R) (hl : Real.log ((l:ℝ)+1) ≤ R)
    (hk : Real.log (((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I) ≤ R)
    (hu' : Real.log (U+1) ≤ R^3) :
    let M := zeroWordHeight I l J d e H G
    let L := Real.log ((((d+J*e:ℕ):ℝ)+1)^Fintype.card I)
    0 ≤ M ∧ M ≤ U * R^6 ∧ 0 ≤ L ∧ L ≤ U * R^6 := by
  intro M L
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hu0 : 0 < U := by linarith
  have hl1 (t : ℕ) : 1 ≤ (t:ℝ)+1 := by simp
  let K := ((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I
  have hk1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (hl1 _) (one_le_pow₀ (hl1 _))
  have hf : 1 ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos J
  have h4 : R ≤ R^4 := le_self_pow₀ hr1 (by decide)
  have h3 : R^3 ≤ R^4 := pow_le_pow_right₀ hr1 (by decide)
  have hD (t : ℕ) (ht : (t:ℝ) ≤ U) :
      Real.log (((t:ℝ)+1)^Fintype.card I) ≤ U*R^4 := by
    rw [Real.log_pow]
    refine le_trans (mul_le_mul hc ((Real.log_le_log (by positivity)
      (add_le_add ht (le_refl 1))).trans hu') (Real.log_nonneg (hl1 _)) hr0.le) ?_
    rw [show R*R^3 = R^4 by ring]
    exact le_mul_of_one_le_left (by positivity) hu
  have hfac : Real.log (J.factorial:ℝ) ≤ U*R^4 := calc
    _ ≤ Real.log (((J:ℝ)+1)^J) := Real.log_le_log (by linarith) (by
      exact_mod_cast (Nat.factorial_le_pow J).trans (Nat.pow_le_pow_left (Nat.le_succ _) J))
    _ ≤ _ := by
      rw [Real.log_pow]
      exact mul_le_mul hj ((Real.log_le_log (by positivity) (add_le_add hj (le_refl 1))).trans
        (hu'.trans h3)) (Real.log_nonneg (hl1 _)) hu0.le
  have hlast : Real.log (((l:ℝ)+1)^J) ≤ U*R^4 := by
    rw [Real.log_pow]
    exact mul_le_mul hj (hl.trans h4) (Real.log_nonneg (hl1 _)) hu0.le
  have hmid : J * (G + Real.log (K * (((d+J*e:ℕ):ℝ)+1))) ≤ U*(3*R^4) := by
    apply mul_le_mul hj _ (add_nonneg hg (Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hk1 (hl1 _)))) hu0.le
    rw [Real.log_mul (by linarith : K ≠ 0) (by positivity)]
    change Real.log K ≤ R at hk
    linarith [(Real.log_le_log (by positivity) (add_le_add hd (le_refl 1))).trans hu']
  have hbound : 7*(U*R^4) ≤ U*R^6 := calc
    _ ≤ R^2*(U*R^4) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring
  have hD' := hD d (le_trans (by exact_mod_cast Nat.le_add_right d (J*e)) hd)
  have hM : 0 ≤ M := by
    unfold M zeroWordHeight
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hH
      (Real.log_nonneg (one_le_pow₀ (hl1 _)))) (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg hg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 (hl1 _))))))
      (Real.log_nonneg hf)) (Real.log_nonneg (one_le_pow₀ (hl1 _)))
  refine ⟨hM,?_,Real.log_nonneg (one_le_pow₀ (hl1 _)),(hD _ hd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 6)) hu0.le)⟩
  unfold M zeroWordHeight
  unfold K at hmid
  linarith [le_mul_of_one_le_right hu0.le (one_le_pow₀ hr1 (n:=4))]
#print axioms chainJetWord
end Q484.JointCrystal
