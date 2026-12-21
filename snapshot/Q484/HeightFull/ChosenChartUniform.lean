import Q484.HeightFull.ChosenChartBalls
namespace Q484.HeightGrid
open Q484.FourierCut Q484.Height Q484.Height.MarkedProjection
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype J] {d : ℕ} {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type}
theorem chosenChartUniform (γ : J → Bool → (Fin d → ℂ) →ₗ[ℂ] ℂ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ (A : FrameForms K d) (E : EllipticChart K)
    {Ω : Set (Fin d → ℝ)} {η ρ B : ℝ}, 0 < η → ρ ≤ 1 →
    (∀ x ∈ Ω, ∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    generatorBalls (A.chart E) Ω η ρ B →
    generatorBalls (chosenChart A E γ) Ω η ρ (max B W) := by
  let f : J × Bool → (Fin d → ℂ) →L[ℂ] ℂ :=
    fun j => ⟨γ j.1 j.2,(γ j.1 j.2).continuous_of_finiteDimensional⟩
  refine ⟨Real.exp ((∑ j, ‖f j‖) * 2),Real.one_le_exp_iff.mpr (by positivity),?_⟩
  intro A E Ω η ρ B hη hρ hu hb
  refine chosenChartBalls A E γ hb ?_
  rintro j b p ⟨x,hx,hp⟩
  have hmem : x ∈ Ω := by
    by_contra hn
    have hz := Metric.infDist_zero_of_mem (show x ∈ Ωᶜ from hn)
    linarith only [hz,hx,hη]
  have hnorm : ‖(fun i => (x i : ℂ))‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu x hmem i).1]
    exact (hu x hmem i).2
  have hp' : ‖p‖ ≤ 2 := by
    have h := (Metric.mem_closedBall.mp hp).trans hρ
    have ht := norm_le_norm_sub_add p (fun i => (x i : ℂ))
    rw [dist_eq_norm] at h
    linarith only [ht,h,hnorm]
  exact (Complex.re_le_norm _).trans (((f (j,b)).le_opNorm p).trans
    (mul_le_mul (Finset.single_le_sum (f:=fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (j,b)))
      hp' (norm_nonneg _) (by positivity)))
#print axioms chosenChartUniform
end
end Q484.HeightGrid

