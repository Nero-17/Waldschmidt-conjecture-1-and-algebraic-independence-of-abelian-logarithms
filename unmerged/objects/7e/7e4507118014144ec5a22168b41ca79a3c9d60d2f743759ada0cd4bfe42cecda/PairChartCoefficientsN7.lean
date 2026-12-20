import Q484.Arch.ChartPolynomial
import Q484.Arch.Series

namespace Q484.Arch

open MvPolynomial

/-- L840–868. Evaluation points are rescaled polytori in the good
rows. The two HasSum assumptions identify the local expansions of the
chart functions and character, before the approximant has been chosen. -/
theorem pairChartCoefficientsN7 {σ F X : Type*} [Fintype σ] [Field F] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W η K r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (good : ∀ x v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      eval (z x v) P = (f x v * h x v ^ M - u x v) / h x v ^ M ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (a : X → MvPolynomial σ F → (Fin d → ℕ) → ℂ) (b : X → (Fin d → ℕ) → ℂ)
    (ha : ∀ x q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => a x q k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)))
    (hb : ∀ x v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z))) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ e, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff e = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ q.support, ‖τ (q.coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ x (j : Fin d → ℕ), (∑ i, j i) ≤ J → ‖a x q j - b x j‖ ≤ ε / r ^ J := by
  obtain ⟨q, hq, hden, hmass, herr⟩ :=
    chart_polynomial ρ i hi P Z M bits D hd hB hW hP hZ
  refine ⟨q, hq, hden, hmass, ?_⟩
  intro x
  let e := fun v => eval (z x v) (MvPolynomial.map ρ q) - f x v * Complex.exp (eval (z x v) Z)
  have hs (v : Fin d → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
      HasSum (fun k => (a x q k - b x k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (e v) := by
    simpa only [sub_mul, e] using (ha x q v hv).sub (hb x v hv)
  intro j hj
  have he := polycircle_series_coeff_le
    (fun i => (a x q i - b x i) * (r : ℂ) ^ (∑ l, i l)) j e
    (by simpa using (hs (fun _ => 1) (by simp)).summable.norm) hs
    (B := ε) (by
      intro v hv
      obtain ⟨hw, hh, hu, hz, he, hbudget⟩ := good x v hv
      exact (herr _ _ _ _ η K hw hη hh hu hz he).trans hbudget)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hj) (norm_nonneg _)).trans he

#print axioms pairChartCoefficientsN7
end Q484.Arch
