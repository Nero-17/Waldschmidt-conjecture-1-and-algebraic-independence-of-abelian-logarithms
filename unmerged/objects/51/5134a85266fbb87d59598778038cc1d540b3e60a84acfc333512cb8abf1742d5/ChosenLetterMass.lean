import Q484.HeightFull.ChosenStageLetterArch
import Q484.HeightFull.ChosenLiftPrice
namespace Q484.HeightGrid
set_option maxHeartbeats 1500000
theorem chosenLetterMass (V : Type) [Fintype V] (Y Y₀ : ℕ)
    (D T fixed s t J₀ registers : ℕ) (archT archLift C₀ R a c u cA P : ℝ) (hP : 0 ≤ P)
    (hR : 2 ≤ R) (hu : 0 ≤ u) (hcA : c+u+u+2 ≤ cA)
    (hT₀ : 0 ≤ archT) (hl : 0 ≤ archLift)
    (hp : archT + archLift ≤ (2:ℝ)^(P*R^a))
    (hy : (Y₀:ℝ) ≤ (2:ℝ)^(P*R^a))
    (hd : ((D:ℝ)+1)^Fintype.card V ≤ (2:ℝ)^(P*R^a))
    (ha : a+2 ≤ c) :
    let B := (Y₀:ℝ) * (((D:ℝ)+1)^Fintype.card V * (archT + archLift))
    let deg := max D (T*fixed)
    let Z := 1 + (s:ℝ)*t*max 1 (C₀*((deg+1:ℕ):ℝ)^fixed)*(1+J₀:ℝ)^registers
    ∀
    (hY : Real.logb 2 (max 1 (Y:ℝ)) ≤ P*R^c)
    (hdeg : (deg:ℝ)+2 ≤ P*R^c)
    (hT : (T:ℝ) ≤ P*R^c)
    
    (hRight : 1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((deg:ℝ)+1)*fixed) +
      Real.logb 2 (1+(J₀:ℝ))*registers ≤ R^u)
    (hlog : Real.logb 2 ((deg:ℝ)+1) ≤ R^u)
    (hV : (Fintype.card V:ℝ) ≤ R^u)
    , (deg:ℝ) ≤ P*R^cA ∧
    (Y:ℝ) * (gridMassFactor V deg * max (B * ((deg+1:ℕ):ℝ)^D) (Z ^ T)) ≤ (2:ℝ)^(P*R^cA) := by
  intro B deg Z hY hdeg hT hRight hlog hV
  have hr : 0 < R := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hBlog : Real.logb 2 (max 1 B) ≤ P*R^c := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    refine (mul_le_mul hy (mul_le_mul hd hp (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ha) hP)
    rw [Real.rpow_add hr,Real.rpow_two,← mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ R^2 by nlinarith) (show 0 ≤ P*R^a by positivity)]
  exact chosenStageLetterArch V Y D T fixed s t J₀ registers B C₀ R c u cA P hP hR hu hcA hB
    hY hdeg hT hBlog hRight hlog hV
#print axioms chosenLetterMass
end Q484.HeightGrid
