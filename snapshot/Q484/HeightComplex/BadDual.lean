import Mathlib

namespace Q484.Height

/-- Recover the bounded real coordinate functionals from the period
spanning hypothesis of marked_line_model. -/
theorem period_dual_of_span (ω₁ ω₂ : ℂ)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂) :
    ∃ (u v : ℂ →L[ℝ] ℝ) (C : ℝ), u ω₁ = 1 ∧ u ω₂ = 0 ∧
      v ω₁ = 0 ∧ v ω₂ = 1 ∧ 0 < C ∧ ‖u‖ ≤ C ∧ ‖v‖ ≤ C := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • ω₁ + x.2 • ω₂
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨a,b,h⟩ := span z
    exact ⟨(a,b), by simpa [f,Complex.real_smul] using h.symm⟩
  have he : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let e := LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs,hs⟩
  let g := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ : g ω₁ = (1,0) := by
    change e.symm ω₁ = _
    apply e.symm_apply_eq.mpr
    change ω₁ = f (1,0)
    simp [f]
  have h₂ : g ω₂ = (0,1) := by
    change e.symm ω₂ = _
    apply e.symm_apply_eq.mpr
    change ω₂ = f (0,1)
    simp [f]
  let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp g
  let v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp g
  refine ⟨u,v,1 + ‖u‖ + ‖v‖,congrArg Prod.fst h₁,congrArg Prod.fst h₂,
    congrArg Prod.snd h₁,congrArg Prod.snd h₂,by positivity,?_,?_⟩
  · linarith [norm_nonneg v]
  · linarith [norm_nonneg u]

end Q484.Height
