import JMapSevenN6Cutoff

namespace Q484.Projection
open scoped ContDiff Topology
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem n6DbarFrameMul {g p : V → ℂ} {x : V}
    (hg : DifferentiableAt ℂ g x) (hp : DifferentiableAt ℝ p x) :
    n6Dbar (fun y => g y * p y) x = g x • n6Dbar p x := by
  unfold n6Dbar
  rw [fderiv_fun_mul (hg.restrictScalars ℝ) hp,hg.fderiv_restrictScalars ℝ]
  let L := fderiv ℂ g x
  let R := fderiv ℝ p x
  ext v : 1
  change (2 : ℝ)⁻¹ • (g x * R v + p x * L v +
    Complex.I * (g x * R (Complex.I • v) + p x * L (Complex.I • v))) =
    g x • ((2 : ℝ)⁻¹ • (R v + Complex.I * R (Complex.I • v)))
  rw [smul_comm (g x) ((2 : ℝ)⁻¹)]
  apply congrArg (fun z : ℂ => (2 : ℝ)⁻¹ • z)
  simp only [map_smul,smul_eq_mul]
  linear_combination (p x * L v) * Complex.I_sq

private theorem n6FrameNorm {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a₁ a₂ : ℝ} {t : ℂ} (ha : a₁ = ‖t‖ * a₂)
    (M : ℕ) {v w : E} (hw : w = t^M • v) :
    ‖a₂^M • w‖ = ‖a₁^M • v‖ := by
  rw [hw,ha]
  simp only [norm_smul,norm_pow,norm_mul,Real.norm_of_nonneg (norm_nonneg t),mul_pow]
  ring

/-- On the translated intersection the two local cutoffs glue, even at
zeros where the two uncut character expressions need not agree. -/
theorem n6DbarOverlap (U : Set V) (ho : IsOpen U) (b : V)
    (t h₁ h₂ f₁ f₂ : V → ℂ) (a₁ a₂ : V → ℝ)
    (eta : ℝ) (he : 0 < eta) (M : ℕ) (B₁ B₂ : ℝ)
    (ht : ∀ x ∈ U, DifferentiableAt ℂ t x)
    (hh : ∀ x ∈ U, h₂ (x+b) = t x * h₁ x)
    (ha : ∀ x ∈ U, a₁ x = ‖t x‖ * a₂ (x+b))
    (hf : ∀ x ∈ U, 0 < ‖h₁ x‖ * a₁ x → f₂ (x+b) = f₁ x)
    (est₁ : N6CutoffEstimate (fun x => ‖h₁ x‖ * a₁ x) a₁ f₁ h₁ eta M B₁)
    (est₂ : N6CutoffEstimate (fun x => ‖h₂ x‖ * a₂ x) a₂ f₂ h₂ eta M B₂) :
    let r₁ := fun x => ‖h₁ x‖ * a₁ x
    let r₂ := fun x => ‖h₂ x‖ * a₂ x
    let p₁ := fun x => n6Cut eta r₁ x • (f₁ x * h₁ x ^ M)
    let p₂ := fun x => n6Cut eta r₂ x • (f₂ x * h₂ x ^ M)
    ∀ x ∈ U, r₂ (x+b) = r₁ x ∧ n6Cut eta r₂ (x+b) = n6Cut eta r₁ x ∧
      p₂ (x+b) = t x ^ M * p₁ x ∧
      n6Dbar p₂ (x+b) = t x ^ M • n6Dbar p₁ x ∧
      ‖a₂ (x+b)^M • p₂ (x+b)‖ = ‖a₁ x^M • p₁ x‖ ∧
      ‖a₂ (x+b)^M • n6Dbar p₂ (x+b)‖ = ‖a₁ x^M • n6Dbar p₁ x‖ ∧
      ‖a₁ x^M • n6Dbar p₁ x‖ ≤ min B₁ B₂ := by
  intro r₁ r₂ p₁ p₂
  have radius (x) (hx : x ∈ U) : r₂ (x+b) = r₁ x := by
    unfold r₁ r₂
    rw [hh x hx,norm_mul,ha x hx]
    ring
  have cut (x) (hx : x ∈ U) : n6Cut eta r₂ (x+b) = n6Cut eta r₁ x := by
    unfold n6Cut
    rw [radius x hx]
  have glue (x) (hx : x ∈ U) : p₂ (x+b) = t x ^ M * p₁ x := by
    unfold p₁ p₂
    rw [cut x hx]
    by_cases low : r₁ x ≤ eta
    · rw [n6Cut_zero he low,zero_smul,zero_smul,mul_zero]
    rw [hf x hx (he.trans (lt_of_not_ge low)),hh x hx,mul_pow]
    simp only [Complex.real_smul]
    ring
  intro x hx
  have smooth : ContDiff ℝ ∞ p₁ := est₁.2.2.2.2.1
  have dg : DifferentiableAt ℂ (fun y => t y ^ M) x := (ht x hx).pow M
  have agree : (fun y => p₂ (y+b)) =ᶠ[𝓝 x] (fun y => t y ^ M * p₁ y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact glue y hy
  have deriv : n6Dbar p₂ (x+b) = t x ^ M • n6Dbar p₁ x := by
    have eq : fderiv ℝ p₂ (x+b) = fderiv ℝ (fun y => t y ^ M * p₁ y) x :=
      (fderiv_comp_add_right (𝕜 := ℝ) (f := p₂) (x := x) b).symm.trans agree.fderiv_eq
    exact (congrArg n6Anti eq).trans (n6DbarFrameMul dg (smooth.differentiable (by simp) x))
  have normEq : ‖a₂ (x+b)^M • n6Dbar p₂ (x+b)‖ = ‖a₁ x^M • n6Dbar p₁ x‖ := by
    rw [deriv,ha x hx]
    simp only [norm_smul,norm_pow,norm_mul,Real.norm_of_nonneg (norm_nonneg (t x)),mul_pow]
    ring
  refine ⟨radius x hx,cut x hx,glue x hx,deriv,
    n6FrameNorm (ha x hx) M (v := p₁ x) (w := p₂ (x+b)) (glue x hx),normEq,?_⟩
  exact le_min (est₁.2.2.2.2.2.2.2.1 x)
    (normEq.symm.trans_le (est₂.2.2.2.2.2.2.2.1 (x+b)))

#print axioms n6DbarOverlap
end
end Q484.Projection
