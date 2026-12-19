import Q484.HeightComplex.ChartLocal

namespace Q484.HeightComplex

theorem chart_sigma_deriv {σ z : ℂ → ℂ} {x z' q : ℂ} (s : ℂ)
    (hd : Differentiable ℂ σ) (hz : HasDerivAt z z' x)
    (hq : σ q ≠ 0) (h₀ : σ (z x) ≠ 0) (h₁ : σ (z x + q) ≠ 0) :
    HasDerivAt (fun a => s * (σ (z a + q) / (σ (z a) * σ q)))
      (s * (σ (z x + q) / (σ (z x) * σ q)) *
        (z' * (deriv σ (z x + q) / σ (z x + q) - deriv σ (z x) / σ (z x)))) x := by
  have hn : HasDerivAt (fun a => σ (z a + q)) (deriv σ (z x + q) * z') x :=
    (hd (z x + q)).hasDerivAt.comp x (hz.add_const q)
  have hb : HasDerivAt (fun a => σ (z a) * σ q) (deriv σ (z x) * z' * σ q) x :=
    ((hd (z x)).hasDerivAt.comp x hz).mul_const (σ q)
  have hne : (fun a => σ (z a) * σ q) x ≠ 0 := mul_ne_zero h₀ hq
  convert (hn.div hb hne).const_mul s using 1
  field_simp

theorem chart_torus_deriv {σ z t γ : ℂ → ℂ} {x z' t' γ' q s : ℂ}
    (hd : Differentiable ℂ σ) (hz : HasDerivAt z z' x)
    (ht : HasDerivAt t t' x) (hg : HasDerivAt γ γ' x)
    (hs : s ≠ 0) (hq : σ q ≠ 0) (h₀ : σ (z x) ≠ 0) (h₁ : σ (z x + q) ≠ 0) :
    let y := fun a => Complex.exp (γ a) *
      (s * (σ (z a + q) / (σ (z a) * σ q)) * Complex.exp (-(t a * q)))
    let d := γ' + z' * (deriv σ (z x + q) / σ (z x + q) - deriv σ (z x) / σ (z x)) - t' * q
    HasDerivAt y (y x * d) x ∧ HasDerivAt (fun a => (y a)⁻¹) (-(y x)⁻¹ * d) x := by
  intro y d
  have hf := chart_sigma_deriv s hd hz hq h₀ h₁
  have hy : HasDerivAt y (y x * d) x := by
    convert hg.cexp.mul (hf.mul (ht.mul_const q).neg.cexp) using 1
    simp only [y, d, Pi.mul_apply, Pi.neg_apply]
    ring
  have hne : y x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (mul_ne_zero hs (div_ne_zero h₁ (mul_ne_zero h₀ hq))) (Complex.exp_ne_zero _))
  refine ⟨hy, ?_⟩
  convert hy.inv hne using 1
  field_simp

end Q484.HeightComplex
