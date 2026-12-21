import Q484.ChartFull.Frequency

namespace Q484.HeightComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem chart_sigma_unit {σ : ℂ → ℂ} {z : E → ℂ} {x : E} {q s : ℂ}
    (hsig : Differentiable ℂ σ) (hz : DifferentiableAt ℂ z x)
    (hs : s ≠ 0) (hq : σ q ≠ 0) (h₀ : σ (z x) ≠ 0) (h₁ : σ (z x + q) ≠ 0) :
    DifferentiableAt ℂ (fun u => s * (σ (z u + q) / (σ (z u) * σ q))) x ∧
    s * (σ (z x + q) / (σ (z x) * σ q)) ≠ 0 := by
  refine ⟨?_, mul_ne_zero hs (div_ne_zero h₁ (mul_ne_zero h₀ hq))⟩
  have hnum : DifferentiableAt ℂ (fun u => σ (z u + q)) x :=
    (hsig _).comp x (hz.add (differentiableAt_const q))
  have hden : DifferentiableAt ℂ (fun u => σ (z u) * σ q) x :=
    ((hsig _).comp x hz).mul (differentiableAt_const (σ q))
  simp only [div_eq_mul_inv]
  exact (differentiableAt_const s).mul (hnum.mul (hden.inv (mul_ne_zero h₀ hq)))

theorem chart_torus_pair {f t γ : E → ℂ} {x : E} (q : ℂ)
    (hf : DifferentiableAt ℂ f x) (hn : f x ≠ 0)
    (ht : DifferentiableAt ℂ t x) (hg : DifferentiableAt ℂ γ x) :
    DifferentiableAt ℂ (fun u => Complex.exp (γ u) * (f u * Complex.exp (-t u * q))) x ∧
    DifferentiableAt ℂ (fun u => (Complex.exp (γ u) * (f u * Complex.exp (-t u * q)))⁻¹) x := by
  have h : DifferentiableAt ℂ (fun u => Complex.exp (γ u) *
      (f u * Complex.exp (-t u * q))) x :=
    hg.cexp.mul (hf.mul (ht.neg.mul (differentiableAt_const q)).cexp)
  exact ⟨h, h.inv (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hn (Complex.exp_ne_zero _)))⟩

theorem chart_frequency_factor {J : Type} (S : Finset J) (h : J → ℤ)
    (f : J → ℂ → ℂ) (ζ : ℂ → ℂ) (A B z : ℂ)
    (hz : DifferentiableAt ℂ ζ z)
    (hf : ∀ j ∈ S, DifferentiableAt ℂ (f j) z)
    (hn : ∀ j ∈ S, f j z ≠ 0) :
    DifferentiableAt ℂ (fun w => Complex.exp (A*w + B*ζ w) *
      ∏ j ∈ S, (f j w) ^ (-h j)) z := by
  classical
  have hp : DifferentiableAt ℂ (fun w => ∏ j ∈ S, (f j w) ^ (-h j)) z := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.prod_insert hj]
      apply DifferentiableAt.mul _ (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
        (fun k hk => hn k (Finset.mem_insert_of_mem hk)))
      have hd := hf j (Finset.mem_insert_self _ _)
      have hn' := hn j (Finset.mem_insert_self _ _)
      cases -h j with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast]
        exact hd.pow n
      | negSucc n =>
        simp only [zpow_negSucc]
        exact (hd.pow (n+1)).inv (pow_ne_zero _ hn')
  have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  exact (((differentiableAt_const A).mul hi).add
    ((differentiableAt_const B).mul hz)).cexp.mul hp

end Q484.HeightComplex
