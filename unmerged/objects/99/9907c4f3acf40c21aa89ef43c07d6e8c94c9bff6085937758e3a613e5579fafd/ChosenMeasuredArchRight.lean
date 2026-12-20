import Q484.HeightFull.ChosenMeasuredArch
namespace Q484.HeightGrid
variable {V Y W Q F : Type} [Fintype V] [Fintype Y] [Field F] [CharZero F]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

theorem chosenMeasuredArchRight (letters : W → Q → Matrix Y Y (MvPolynomial V F))
    (D T fixed m Δ e s t J₀ registers : ℕ) (B C₀ R c u cA : ℝ)
    (hR : 2 ≤ R) (hu : 0 ≤ u) (hcA : c+u+u+2 ≤ cA)
    (hB : 0 ≤ B)  :
    let deg := max D (T*fixed)
    let Z := 1 + (s:ℝ)*t*max 1 (C₀*((deg+1:ℕ):ℝ)^fixed)*(1+J₀:ℝ)^registers
    ∀
    (hY : Real.logb 2 (max 1 (Fintype.card Y:ℝ)) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hdeg : (deg:ℝ)+2 ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hT : (T:ℝ) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hBlog : Real.logb 2 (max 1 B) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hRight : 1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((deg:ℝ)+1)*fixed) +
      Real.logb 2 (1+(J₀:ℝ))*registers ≤ R^u)
    (hlog : Real.logb 2 ((deg:ℝ)+1) ≤ R^u)
    (hV : (Fintype.card V:ℝ) ≤ R^u)
    (hmass : ∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor V deg * max (B * ((deg+1:ℕ):ℝ)^D) (Z^T))),
    let archM := (m:ℝ)*(Δ:ℝ)^(2*e)*R^cA
    (deg:ℝ) ≤ archM ∧
      ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM := by
  intro deg Z hY hdeg hT hBlog hRight hlog hV hmass
  exact chosenMeasuredArch letters deg D T m Δ e B Z R c u cA hR hu hcA hB
    (by unfold Z; positivity) hY hdeg (le_max_left ..) hT hBlog
    ((jointRightBits s t fixed deg J₀ registers C₀).trans hRight) hlog hV hmass
#print axioms chosenMeasuredArchRight
end Q484.HeightGrid
