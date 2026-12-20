import Q484.HeightFull.ChosenJointArchBits
namespace Q484.HeightGrid
variable {V Y W Q F : Type} [Fintype V] [Fintype Y] [Field F] [CharZero F]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

theorem chosenMeasuredArch (letters : W → Q → Matrix Y Y (MvPolynomial V F))
    (deg D T m Δ e : ℕ) (B Z R c u cA : ℝ)
    (hR : 2 ≤ R) (hu : 0 ≤ u) (hcA : c+u+u+2 ≤ cA)
    (hB : 0 ≤ B) (hZ : 0 < Z)
    (hY : Real.logb 2 (max 1 (Fintype.card Y:ℝ)) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hdeg : (deg:ℝ)+2 ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hD : D ≤ deg) (hT : (T:ℝ) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hBlog : Real.logb 2 (max 1 B) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hZlog : Real.logb 2 Z ≤ R^u)
    (hlog : Real.logb 2 ((deg:ℝ)+1) ≤ R^u)
    (hV : (Fintype.card V:ℝ) ≤ R^u)
    (hmass : ∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor V deg * max (B * ((deg+1:ℕ):ℝ)^D) (Z^T))) :
    let archM := (m:ℝ)*(Δ:ℝ)^(2*e)*R^cA
    (deg:ℝ) ≤ archM ∧
      ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM := by
  intro archM
  obtain ⟨hd,hb⟩ := jointArchBits_bound V (Fintype.card Y) deg D T hB hZ
  have hs : jointArchBits V (Fintype.card Y) deg D T B Z ≤ archM :=
    (jointArchBits_scale V (Fintype.card Y) deg D T m Δ e B Z R c u hR hu hY hdeg hD hT
      hBlog hZlog hlog hV).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hcA)
        (by positivity))
  exact ⟨hd.trans hs,fun v σ q x => (hmass v σ q x).trans
    (hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs))⟩
#print axioms chosenMeasuredArch
end Q484.HeightGrid
