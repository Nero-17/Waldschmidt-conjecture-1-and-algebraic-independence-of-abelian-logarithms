import Q484.SignedFull.MarkedFamilyShift
namespace Q484.HeightGrid
open Q484.Tensor Q484.Crystal NumberField MvPolynomial

theorem cm_dense_compat {K F R Cp L : Type} [Field K] [Field F] [Algebra K F]
    [NormedField R] [CharZero R] [NormedField L] [CharZero L] [NormedField Cp] [CharZero Cp]
    (j : K → R) (dense : DenseRange j)
    (incl₀ : R →ₐ[ℚ] Cp) (emb : R →ₐ[ℚ] L)
    (hc : Continuous incl₀) (he : Continuous emb)
    (ρ : F →+* L) (σ : F →+* Cp)
    (base₀ : ∀ a, emb (j a) = ρ (algebraMap K F a))
    (base₁ : ∀ a, incl₀ (j a) = σ (algebraMap K F a))
    (φ : L →+* Cp) (iso : Isometry φ) (extends₀ : ∀ a, φ (ρ a) = σ a)
    (y : R) : φ (emb y) = incl₀ y := by
  refine dense.induction_on y (isClosed_eq (iso.continuous.comp he) hc) ?_
  intro a
  change φ (emb (j a)) = incl₀ (j a)
  rw [base₀,extends₀,base₁]

theorem cm_disc_budget {K : Type} [NormedField K] {a b : K} {size prec height bits : ℝ}
    {t : ℕ} (pair : localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) a b)
    (hs : size ≤ bits) (hp : height + (t : ℝ)*bits ≤ 80*prec) :
    localPair ((2:ℝ)^bits) ((2:ℝ)^(-(height + (t : ℝ)*bits))) a b := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  exact ⟨pair.1.trans h,pair.2.1.trans h,pair.2.2.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

theorem cm_disc_data {F I J V : Type} [Field F] [NumberField F] (row col : J → I)
    (scale : ℕ) (u : V → Option (MarkIndex I J)) (D : MvPolynomial V F)
    {cost : ℝ} {cut jet d : ℕ} (deg : (D.totalDegree : ℝ) ≤ cost)
    (budget : 2 * cost ≤ (cut:ℝ) + jet) (den : clearsGrid d D) :
    (chartSubstitution row col scale u D).totalDegree ≤ cut + jet ∧
    clearsGrid d (rename id (chartSubstitution row col scale u D)) := by
  refine ⟨(chartSubstitution_degree row col scale u D).trans ?_, cm_chart_clear_substitution row col scale u D den⟩
  exact_mod_cast (show (D.totalDegree : ℝ) * 2 ≤ (cut : ℝ) + jet by linarith)
end Q484.HeightGrid
