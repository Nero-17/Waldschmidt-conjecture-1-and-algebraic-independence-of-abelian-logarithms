import Q484.Arch.PolyRound

namespace Q484.Height
open MvPolynomial

/-- One choice for all letters and all tests. The weights may depend on
the letter, evaluation point and jet order, after rounding has taken place. -/
theorem gaussianDyadic_polynomial_family {ι σ F : Type*} [Field F]
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I) (bits : ℕ)
    (p : ι → MvPolynomial σ ℂ) :
    ∃ q : ι → MvPolynomial σ F, ∀ r,
      (q r).support ⊆ (p r).support ∧ (q r).totalDegree ≤ (p r).totalDegree ∧
      (∀ e, ∃ a b : ℤ, (2 : F) ^ bits * (q r).coeff e = (a : F) + (b : F) * i) ∧
      (∀ e, ‖ρ ((q r).coeff e) - (p r).coeff e‖ ≤ 2 / (2 : ℝ) ^ bits) ∧
      (∀ (τ : F →+* ℂ) e, ‖τ ((q r).coeff e)‖ ≤ ‖(p r).coeff e‖ + 2 / (2 : ℝ) ^ bits) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ (q r).support, ‖τ ((q r).coeff e)‖) ≤
        (∑ e ∈ (p r).support, ‖(p r).coeff e‖) +
          (p r).support.card * (2 / (2 : ℝ) ^ bits)) ∧
      (∀ w : (σ →₀ ℕ) → ℂ,
        ‖(∑ e ∈ (q r).support, ρ ((q r).coeff e) * w e) -
          ∑ e ∈ (p r).support, (p r).coeff e * w e‖ ≤
            2 / (2 : ℝ) ^ bits * ∑ e ∈ (p r).support, ‖w e‖) ∧
      ∀ z : σ → ℂ, ‖eval z (MvPolynomial.map ρ (q r)) - eval z (p r)‖ ≤
        2 / (2 : ℝ) ^ bits * ∑ e ∈ (p r).support, ‖e.prod (fun j n => z j ^ n)‖ := by
  classical
  refine Classical.axiomOfChoice (r := fun (r : ι) (Q : MvPolynomial σ F) =>
      Q.support ⊆ (p r).support ∧ Q.totalDegree ≤ (p r).totalDegree ∧
      (∀ e, ∃ a b : ℤ, (2 : F) ^ bits * Q.coeff e = (a : F) + (b : F) * i) ∧
      (∀ e, ‖ρ (Q.coeff e) - (p r).coeff e‖ ≤ 2 / (2 : ℝ) ^ bits) ∧
      (∀ (τ : F →+* ℂ) e, ‖τ (Q.coeff e)‖ ≤ ‖(p r).coeff e‖ + 2 / (2 : ℝ) ^ bits) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ Q.support, ‖τ (Q.coeff e)‖) ≤
        (∑ e ∈ (p r).support, ‖(p r).coeff e‖) +
          (p r).support.card * (2 / (2 : ℝ) ^ bits)) ∧
      (∀ w : (σ →₀ ℕ) → ℂ,
        ‖(∑ e ∈ Q.support, ρ (Q.coeff e) * w e) -
          ∑ e ∈ (p r).support, (p r).coeff e * w e‖ ≤
            2 / (2 : ℝ) ^ bits * ∑ e ∈ (p r).support, ‖w e‖) ∧
      ∀ z : σ → ℂ, ‖eval z (MvPolynomial.map ρ Q) - eval z (p r)‖ ≤
        2 / (2 : ℝ) ^ bits * ∑ e ∈ (p r).support, ‖e.prod (fun j n => z j ^ n)‖) ?_
  intro r
  obtain ⟨d, a, b, hd, hnorm, herr⟩ :=
    Q484.Arch.gaussianDyadic_family ρ i hi bits (fun e => (p r).coeff e)
  let q : MvPolynomial σ F := ∑ e ∈ (p r).support, monomial e (d e)
  have hcoeff (e : σ →₀ ℕ) : q.coeff e = if e ∈ (p r).support then d e else 0 := by
    simp [q, MvPolynomial.coeff_monomial]
  have hs : q.support ⊆ (p r).support := by
    intro e he
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp he) ((hcoeff e).trans (ite_eq_right h))
  have hb (τ : F →+* ℂ) (e : σ →₀ ℕ) :
      ‖τ (q.coeff e)‖ ≤ ‖(p r).coeff e‖ + 2 / (2 : ℝ) ^ bits := by
    rw [hcoeff]
    split
    · exact hnorm τ e
    · rw [map_zero, norm_zero]
      positivity
  refine ⟨q, hs, ?_, ?_, ?_, hb, ?_, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    exact Finset.sup_le fun e he =>
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ n => n)) (hs he)
  · intro e
    rw [hcoeff]
    by_cases h : e ∈ (p r).support
    · rw [ite_eq_left h]
      exact ⟨a e, b e, (hd e).1⟩
    · exact ⟨0, 0, by simp [h]⟩
  · intro e
    rw [hcoeff]
    by_cases h : e ∈ (p r).support
    · rw [ite_eq_left h]
      exact (hd e).2
    · rw [ite_eq_right h, map_zero, not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr h),
        sub_zero, norm_zero]
      positivity
  · intro τ
    calc
      _ ≤ ∑ e ∈ (p r).support, ‖τ (q.coeff e)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ e ∈ (p r).support, (‖(p r).coeff e‖ + 2 / (2 : ℝ) ^ bits) :=
        Finset.sum_le_sum fun e _ => hb τ e
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  · intro w
    have hw : (∑ e ∈ q.support, ρ (q.coeff e) * w e) =
        ∑ e ∈ (p r).support, ρ (d e) * w e := by
      rw [Finset.sum_subset (f := fun e => ρ (q.coeff e) * w e) hs (fun e _ he => by
        rw [not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr he), map_zero, zero_mul])]
      exact Finset.sum_congr rfl fun e he => by rw [hcoeff, ite_eq_left he]
    rw [hw]
    exact herr (p r).support w
  · intro z
    have hp : eval z (p r) =
        ∑ e ∈ (p r).support, (p r).coeff e * e.prod (fun j n => z j ^ n) := by
      conv_lhs => rw [MvPolynomial.as_sum (p r)]
      simp only [map_sum, MvPolynomial.eval_monomial]
    rw [hp]
    simp only [q, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    exact herr (p r).support (fun e => e.prod (fun j n => z j ^ n))

end Q484.Height
