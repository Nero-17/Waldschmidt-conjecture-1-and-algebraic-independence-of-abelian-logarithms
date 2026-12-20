import Q484.Main.PeriodSelection

namespace Q484.Main
open Q484.Readout Matrix
open scoped BigOperators

variable {ι V : Type} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V]

/-- Real coordinates on the period vectors and their imaginary translates.
The two coordinate functions are determined by the same comparison as the readout. -/
theorem period_real_coordinates (e : (ι → ℂ) ≃ₗ[ℂ] V)
    (w : ι → V) (hw : ∀ i, e (Pi.single i 1) = w i)
    (u : V) (x y : ι → ℝ) :
    (∑ i, ((x i : ℂ) + (y i : ℂ) * Complex.I) • w i) = u ↔
      (∀ i, (e.symm u i).re = x i) ∧ (∀ i, (e.symm u i).im = y i) := by
  have h : e.symm (∑ i, ((x i : ℂ) + (y i : ℂ) * Complex.I) • w i) =
      fun i => (x i : ℂ) + (y i : ℂ) * Complex.I := by
    simp only [← hw, map_sum, map_smul, LinearEquiv.symm_apply_apply]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e.symm.injective.eq_iff, h]
  constructor
  · intro he
    rw [← he]
    simp
  · rintro ⟨hr, hi⟩
    funext i
    rw [← hr i, ← hi i, Complex.re_add_im]

/-- The normalized matrix rows give the dual coordinates, including on
the marked logarithm, without choosing another logarithm or period frame. -/
theorem period_dual_readout (e : (ι → ℂ) ≃ₗ[ℂ] V)
    (t : V ≃ₗ[ℂ] (ι → ℂ)) (τ : ℂ) (hτ : τ ≠ 0)
    (w : ι → V) (hw : ∀ i, e (Pi.single i 1) = w i) :
    (∀ i j, (scaledPeriod e t τ *ᵥ t (w j)) i / τ = if i = j then 1 else 0) ∧
    (∀ u : V, ∀ x y : ι → ℝ,
      (∑ i, ((x i : ℂ) + (y i : ℂ) * Complex.I) • w i) = u ↔
      (∀ i, ((scaledPeriod e t τ *ᵥ t u) i / τ).re = x i) ∧
      (∀ i, ((scaledPeriod e t τ *ᵥ t u) i / τ).im = y i)) := by
  have hd (u : V) (i : ι) :
      (scaledPeriod e t τ *ᵥ t u) i / τ = e.symm u i := by
    rw [scaledPeriod_marked, Pi.smul_apply, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hτ]
  constructor
  · intro i j
    rw [hd, ← hw j, LinearEquiv.symm_apply_apply]
    simp [Pi.single_apply, eq_comm]
  · intro u x y
    simp only [hd]
    exact period_real_coordinates e w hw u x y

end Q484.Main
