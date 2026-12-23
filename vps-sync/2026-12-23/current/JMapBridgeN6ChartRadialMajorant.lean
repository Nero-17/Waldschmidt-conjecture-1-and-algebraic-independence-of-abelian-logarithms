import Q484.Arch.Support

namespace Q484.PackSeven
open MvPolynomial

noncomputable def n6RadialMass {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (r : ℝ) :=
  ∑ e ∈ P.support, ‖P.coeff e‖ * r^(∑ i, e i)

theorem n6EvalRadialMass {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ)
    (r : ℝ) (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ r) :
    ‖eval x P‖ ≤ n6RadialMass P r := by
  rw [MvPolynomial.eval_eq']
  unfold n6RadialMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

/- N6Jet, line 868. At n6OriginalTaylorJetOperator use its W r and
   rad on the same chart, R = smoothR (m j) and its fixed exponent w.
   Restrict the closed polydisc estimates to the unit torus. The actual
   chart coefficients must discharge hW, and the original Z r,Y r
   coefficients must discharge hZY with H j. The positive radius and
   jet extraction budget are separate inputs at that call. -/
theorem n6ChartRadialMajorant {σ : Type*} [Fintype σ] {n : ℕ}
    (W : σ → MvPolynomial (Fin n) ℂ) (rad : ℝ) (hr : 0 ≤ rad)
    (R : ℝ) (hR : 0 ≤ R) (w : ℕ) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    let chart := fun l => eval (fun i => (rad : ℂ) * x i) (W l)
    (∀ l, ‖chart l‖ ≤ n6RadialMass (W l) rad) ∧
    ((∀ l, n6RadialMass (W l) rad ≤ R^w) →
      (∀ l, ‖chart l‖ ≤ R^w) ∧
      (∀ Z : MvPolynomial σ ℂ, ‖eval chart Z‖ ≤ n6RadialMass Z (R^w))) := by
  intro chart
  have scaled (i : Fin n) : ‖(rad : ℂ) * x i‖ ≤ rad := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr (hx i)
  have first (l : σ) : ‖chart l‖ ≤ n6RadialMass (W l) rad :=
    n6EvalRadialMass (W l) rad _ scaled
  refine ⟨first, ?_⟩
  intro hW
  have bound (l : σ) := (first l).trans (hW l)
  exact ⟨bound, fun Z => n6EvalRadialMass Z (R^w) chart bound⟩

theorem n6ChartTorusArguments {σ : Type*} [Fintype σ] {n : ℕ}
    (W : σ → MvPolynomial (Fin n) ℂ) (rad : ℝ) (hr : 0 ≤ rad)
    (R : ℝ) (hR : 0 ≤ R) (w H : ℕ) (Z Y : MvPolynomial σ ℂ)
    (hW : ∀ l, n6RadialMass (W l) rad ≤ R^w)
    (hZY : n6RadialMass Z (R^w) + n6RadialMass Y (R^w) ≤ (H:ℝ)*Real.log 2) :
    ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ = 1) →
      let chart := fun l => eval (fun i => (rad : ℂ) * x i) (W l)
      (∀ l, ‖chart l‖ ≤ R^w) ∧ ‖eval chart Z‖ + ‖eval chart Y‖ ≤ (H:ℝ)*Real.log 2 := by
  intro x hx chart
  obtain ⟨bound,ev⟩ := (n6ChartRadialMajorant W rad hr R hR w x (fun i => (hx i).le)).2 hW
  exact ⟨bound,(add_le_add (ev Z) (ev Y)).trans hZY⟩

#print axioms n6ChartRadialMajorant
#print axioms n6ChartTorusArguments
end Q484.PackSeven
