import Q484.HeightFull.ChosenStageLetterArch
namespace Q484.JointCrystal
open Q484.HeightGrid
set_option maxHeartbeats 2600000

theorem manyPairLetterPrice (V : Type) [Fintype V] (Y D T fixed s t J registers : ℕ)
    (B C R c r P : ℝ) (hP : 0 ≤ P) (hR : 8 ≤ R) (hr : c+8 ≤ r)
    (hB : 0 ≤ B) (hY : (Y:ℝ) ≤ (2:ℝ)^(P*R^c)) (hb : B ≤ (2:ℝ)^(P*R^c))
    (hs : (s:ℝ) ≤ (2:ℝ)^R) (ht : (t:ℝ) ≤ (2:ℝ)^R)
    (hc : C ≤ (2:ℝ)^R) (hf : (fixed:ℝ) ≤ R)
    (hj : 1+(J:ℝ) ≤ (2:ℝ)^R) (hg : (registers:ℝ) ≤ R) (hv : (Fintype.card V:ℝ) ≤ R)
    (hT : (T:ℝ) ≤ P*R^c) :
    let deg := max D (T*fixed)
    let Z := 1 + (s:ℝ)*t*max 1 (C*((deg+1:ℕ):ℝ)^fixed)*(1+J:ℝ)^registers
    (deg:ℝ)+2 ≤ P*R^c → (deg:ℝ)+1 ≤ (2:ℝ)^R →
    (deg:ℝ) ≤ P*R^r ∧ (Y:ℝ) * (gridMassFactor V deg *
      max (B * ((deg+1:ℕ):ℝ)^D) (Z ^ T)) ≤ (2:ℝ)^(P*R^r) := by
  intro deg Z hd hdeg
  have hr0 : 0 ≤ R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have h3 : R ≤ R^(3:ℝ) := by
    rw [Real.rpow_ofNat]
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 3)
  have lg {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ (2:ℝ)^y) : Real.logb 2 (max 1 x) ≤ y :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
      (max_le (Real.one_le_rpow (by norm_num) hy) hx)
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (deg:ℝ)+1)).mpr hdeg
  have hj' := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 1+(J:ℝ))).mpr hj
  refine chosenStageLetterArch V Y D T fixed s t J registers B C R c 3 r P hP
    (by linarith) (by norm_num) (by linarith) hB (lg (by positivity) hY) hd hT
    (lg (by positivity) hb) ?_ (hlog.trans h3) (hv.trans h3)
  rw [Real.rpow_ofNat]
  have h1 := (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg fixed)).trans
    (mul_le_mul_of_nonneg_left hf hr0)
  have h2 := (mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg registers)).trans
    (mul_le_mul_of_nonneg_left hg hr0)
  have h4 := mul_le_mul_of_nonneg_left hR (sq_nonneg R)
  have h5 := le_self_pow₀ hr1 (by decide : (2:ℕ) ≠ 0)
  linarith only [lg hr0 hs,lg hr0 ht,lg hr0 hc,h1,h2,h4,h5,hr1]

#print axioms manyPairLetterPrice
end Q484.JointCrystal
