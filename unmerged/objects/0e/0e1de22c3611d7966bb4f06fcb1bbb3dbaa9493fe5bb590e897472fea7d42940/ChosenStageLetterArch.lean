import Q484.HeightFull.ChosenMeasuredArchRight
namespace Q484.HeightGrid
set_option maxHeartbeats 1800000
theorem jointArchBits_scale_real (V : Type) [Fintype V] (Y D L T : ℕ) (B Z R c u P : ℝ) (hP : 0 ≤ P)
    (hR : 2 ≤ R) (hu : 0 ≤ u)
    (hY : Real.logb 2 (max 1 (Y:ℝ)) ≤ P*R^c)
    (hD : (D:ℝ)+2 ≤ P*R^c)
    (hL : L ≤ D) (hT : (T:ℝ) ≤ P*R^c)
    (hB : Real.logb 2 (max 1 B) ≤ P*R^c)
    (hZ : Real.logb 2 Z ≤ R^u)
    (hlog : Real.logb 2 ((D:ℝ)+1) ≤ R^u)
    (hV : (Fintype.card V:ℝ) ≤ R^u) :
    jointArchBits V Y D L T B Z ≤ P*R^(c+u+u+2) := by
  let A := P*R^c
  have hR₀ : 0 < R := by linarith
  have hp : 1 ≤ R^u := Real.one_le_rpow (by linarith) hu
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ : A ≤ A*R^u := le_mul_of_one_le_right hA hp
  have h₂ : A*R^u ≤ A*R^u*R^u := le_mul_of_one_le_right (by positivity) hp
  have h₃ : Real.logb 2 ((D:ℝ)+1) * (((D:ℝ)+2)*Fintype.card V) ≤ A*R^u*R^u := by
    rw [mul_comm _ (((D:ℝ)+2)*Fintype.card V)]
    exact mul_le_mul (mul_le_mul hD hV (by positivity) (by positivity)) hlog
      (Real.logb_nonneg (by norm_num) (by simp)) (by positivity)
  have h₄ : Real.logb 2 ((D:ℝ)+1) * L ≤ A*R^u := by
    rw [mul_comm]
    have hl : (L:ℝ) ≤ A := (show (L:ℝ) ≤ D from by exact_mod_cast hL).trans
      ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hD)
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))
  have h₅ : Real.logb 2 Z * T ≤ A*R^u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hT (by positivity))
  rw [Real.rpow_add hR₀,Real.rpow_add hR₀,Real.rpow_add hR₀,Real.rpow_two,
    ← mul_assoc,← mul_assoc,← mul_assoc]
  change _ ≤ A*R^u*R^u*R^2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ R^2 by nlinarith) (by positivity))
  change (D:ℝ)+2 ≤ A at hD
  change _ ≤ A at hY hB
  unfold jointArchBits
  apply max_le
  · linarith only [hD,h₁,h₂,Nat.cast_nonneg (α:=ℝ) D]
  · rw [add_max,add_max]
    apply max_le <;> linarith only [hY,h₃,hB,h₄,h₅,h₁,h₂,hA]

theorem chosenStageLetterArch (V : Type) [Fintype V] (Y : ℕ)
    (D T fixed s t J₀ registers : ℕ) (B C₀ R c u cA P : ℝ) (hP : 0 ≤ P)
    (hR : 2 ≤ R) (hu : 0 ≤ u) (hcA : c+u+u+2 ≤ cA)
    (hB : 0 ≤ B)  :
    let deg := max D (T*fixed)
    let Z := 1 + (s:ℝ)*t*max 1 (C₀*((deg+1:ℕ):ℝ)^fixed)*(1+J₀:ℝ)^registers
    ∀
    (hY : Real.logb 2 (max 1 (Y:ℝ)) ≤ P*R^c)
    (hdeg : (deg:ℝ)+2 ≤ P*R^c)
    (hT : (T:ℝ) ≤ P*R^c)
    (hBlog : Real.logb 2 (max 1 B) ≤ P*R^c)
    (hRight : 1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((deg:ℝ)+1)*fixed) +
      Real.logb 2 (1+(J₀:ℝ))*registers ≤ R^u)
    (hlog : Real.logb 2 ((deg:ℝ)+1) ≤ R^u)
    (hV : (Fintype.card V:ℝ) ≤ R^u)
    , (deg:ℝ) ≤ P*R^cA ∧
    (Y:ℝ) * (gridMassFactor V deg * max (B * ((deg+1:ℕ):ℝ)^D) (Z ^ T)) ≤ (2:ℝ)^(P*R^cA) := by
  intro deg Z hY hdeg hT hBlog hRight hlog hV
  have hs := (jointArchBits_scale_real V Y deg D T B Z R c u P hP hR hu hY hdeg
    (le_max_left ..) hT hBlog ((jointRightBits s t fixed deg J₀ registers C₀).trans hRight)
    hlog hV).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hcA) hP)
  obtain ⟨hd,hb⟩ := jointArchBits_bound V Y deg D T hB (show 0 < Z by unfold Z; positivity)
  exact ⟨hd.trans hs,hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs)⟩
#print axioms chosenStageLetterArch
end Q484.HeightGrid
