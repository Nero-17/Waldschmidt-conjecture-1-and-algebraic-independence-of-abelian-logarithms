import Q484.HeightComplex.PrincipalFW
import Q484.HeightComplex.FamilyBits
import Q484.PositiveSection.LetterAbsorb

namespace Q484.Height
open Q484.Scales Filter
set_option maxHeartbeats 2400000

theorem family_terms_card (S : Finset ℂ) (M : ℕ) :
    (FW.terms S M).card ≤ S.card * M + 1 := by
  classical
  unfold FW.terms
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_image_le.trans ?_
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)

theorem family_laurent_mass {x R X h a : ℝ} {M : ℕ} (S : Finset ℂ)
    (hx : 1 ≤ x) (hr : 10 ≤ R) (hm : (M:ℝ) ≤ 2*x*R^2)
    (hs : (S.card:ℝ) ≤ R) (hX : 0 ≤ X) (hX' : X ≤ (2:ℝ)^x)
    (hh : 0 ≤ h) (hh' : h ≤ R) (ha : a ≤ R) :
    (FW.terms S M).card * (X*h*(max 1 a)^M) ≤ Real.exp (x*R^4) := by
  have hr' : 1 ≤ R := by linarith
  have hx' : 0 ≤ x := by linarith
  have hcard : ((FW.terms S M).card:ℝ) ≤ Real.exp (R*M) := by
    have h : ((FW.terms S M).card:ℝ) ≤ (S.card:ℝ)*M+1 := by
      exact_mod_cast family_terms_card S M
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_right hs (by positivity)) le_rfl).trans
      (Real.add_one_le_exp _))
  have hxe : X ≤ Real.exp x := by
    refine hX'.trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left hx' (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  have hre : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have hbase : max 1 a ≤ Real.exp R := (max_le hr' ha).trans hre
  have hpow : (max 1 a)^M ≤ Real.exp ((M:ℝ)*R) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hbase _
  refine (mul_le_mul hcard (mul_le_mul (mul_le_mul hxe (hh'.trans hre) hh
    (Real.exp_pos _).le) hpow (by positivity) (by positivity)) (by positivity)
      (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hp : x ≤ x*R^3 := le_mul_of_one_le_right hx' (one_le_pow₀ hr')
  have hq : R ≤ x*R^3 := by
    calc
      _ = R^1 := by ring
      _ ≤ R^3 := pow_le_pow_right₀ hr' (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hx
  linarith only [hp, hq, mul_le_mul_of_nonneg_right hm (show 0 ≤ R by linarith),
    mul_le_mul_of_nonneg_left (show 6 ≤ R by linarith) (show 0 ≤ x*R^3 by positivity)]

theorem family_laurent_exp {x R y : ℝ} {M n : ℕ} (bits : ℕ)
    (hx : 1 ≤ x) (hr : 10 ≤ R) (hm : (M:ℝ) ≤ 2*x*R^2)
    (hn : (n:ℝ) ≤ R) (hy : y ≤ Real.exp (2*R)) :
    Real.exp (x*R^4)^n * (((M:ℝ)+1)*(max 1 y)^M) + 2/(2:ℝ)^bits ≤
      Real.exp (x*R^6) := by
  have hr' : 1 ≤ R := by linarith
  have hp : max 1 y ≤ Real.exp (2*R) :=
    max_le (Real.one_le_exp_iff.mpr (by linarith)) hy
  have hpow : (max 1 y)^M ≤ Real.exp ((M:ℝ)*(2*R)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hp _
  have hb : 2/(2:ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.add_one_le_exp (M:ℝ)) hpow (by positivity) (by positivity))
      (show 0 ≤ Real.exp (x*R^4)^n by positivity)) hb).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  let t := (n:ℝ)*(x*R^4) + ((M:ℝ) + (M:ℝ)*(2*R))
  have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr (by unfold t; positivity)
  calc
    _ ≤ Real.exp t * 3 := by change Real.exp t + 2 ≤ _; linarith
    _ ≤ Real.exp t * Real.exp 2 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 2]) (by positivity)
    _ = Real.exp (t+2) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₁ : x*R^2 ≤ x*R^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (by decide)) (by positivity)
      have h₂ : x*R^3 ≤ x*R^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (by decide)) (by positivity)
      have h₃ : 1 ≤ x*R^5 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hr')
      unfold t
      linarith only [h₁,h₂,h₃,hm,mul_le_mul_of_nonneg_right hm (show 0 ≤ R by linarith),
        mul_le_mul_of_nonneg_right hn (show 0 ≤ x*R^4 by positivity),
        mul_le_mul_of_nonneg_left hr (show 0 ≤ x*R^5 by positivity)]

end Q484.Height

