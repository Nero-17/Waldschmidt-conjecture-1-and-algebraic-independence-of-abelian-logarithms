import JActualMilneEnergy
namespace Q484.PositiveSection

theorem milneClosedEnergy {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (d : X → Y) (p : Y → X) (δ : Y →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] Y)
    (Δ : Y → Y) (u w : Y) {K M : ℝ}
    (hkm : 0 < K * M)
    (hΔ : Δ u = d (p u) + q (δ u))
    (hcomplex : ∀ x, δ (d x) = 0)
    (hadj : ∀ x y, inner ℂ (d x) y = inner ℂ x (p y))
    (hadj' : ∀ y z, inner ℂ (δ y) z = inner ℂ y (q z))
    (hclosed : δ w = 0) (hsol : Δ u = w)
    (hcurv : K * M * ‖u‖ ^ 2 ≤ ‖p u‖ ^ 2 + ‖δ u‖ ^ 2) :
    δ u = 0 ∧ d (p u) = w ∧ ‖p u‖ ≤ (Real.sqrt (K * M))⁻¹ * ‖w‖ := by
  have haux : δ (q (δ u)) = 0 := by
    rw [← hsol,hΔ,map_add,hcomplex,zero_add] at hclosed
    exact hclosed
  have hq : q (δ u) = 0 := by
    have h := hadj' (q (δ u)) (δ u)
    rw [haux,inner_zero_left] at h
    exact inner_self_eq_zero.mp h.symm
  have hu : δ u = 0 := by
    have h := hadj' u (δ u)
    rw [hq,inner_zero_right] at h
    exact inner_self_eq_zero.mp h
  rw [hq,add_zero] at hΔ
  refine ⟨hu,hΔ.symm.trans hsol,?_⟩
  apply milneEnergyEstimate Δ p u w hkm _ _ hsol
  · simpa only [hu,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using hcurv
  · rw [hΔ,hadj]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (p u)).symm

end Q484.PositiveSection
