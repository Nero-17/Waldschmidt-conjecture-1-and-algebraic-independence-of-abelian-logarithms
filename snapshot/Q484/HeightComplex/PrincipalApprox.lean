import Q484.HeightComplex.Principal

noncomputable section
namespace Q484.Height
open MvPolynomial Q484.Smooth

variable {σ ι T : Type*} [Fintype σ]

/-- Analytic input for the elliptic Laurent truncation. The constant and
simple parts have n=0. For h≥2 take n=h-2, with the signed Laurent
coefficient divided by (n+1)! in c. The seed functions are 1, the zeta
differences and the shifted Weierstrass functions. -/
structure LaurentEstimate (L : T → ℂ) (d : (T → ℂ) → T → ℂ)
    (f : ι → T → ℂ) (s : Finset ι) (n : ι → ℕ) (c : ι → ℂ)
    (M : ℕ) (A : ℝ) : Prop where
  order : ∀ i ∈ s, n i ≤ M
  coeff : ∀ i ∈ s, ‖c i‖ * (n i).factorial ≤ A
  error : ∀ x, ‖(∑ i ∈ s, c i * (d^[n i]) (f i) x) - L x‖ ≤ A * (1/2)^M

theorem laurent_signed_coeff (a : ℂ) (n : ℕ) :
    ‖a * (-1 : ℂ)^n / ((n+1).factorial : ℂ)‖ * n.factorial ≤ ‖a‖ := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_natCast, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n+1).factorial)).mpr
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))) (norm_nonneg _)

theorem laurent_approximation (V : σ → MvPolynomial σ ℂ)
    (v : T → σ → ℂ) (L : T → ℂ) (d : (T → ℂ) → T → ℂ)
    (f : ι → T → ℂ) (s : Finset ι) (n : ι → ℕ) (c : ι → ℂ)
    {M D : ℕ} {A B H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (analytic : LaurentEstimate L d f s n c M A)
    (chain : ∀ q : MvPolynomial σ ℂ, ∀ x,
      eval (v x) (∑ j, V j * pderiv j q) = d (fun y => eval (v y) q) x)
    (hv : ∀ j, simplexMass (V j) ≤ B) (hd : ∀ j, (V j).totalDegree ≤ D)
    (p : ι → MvPolynomial σ ℂ) (hp : ∀ i ∈ s, (p i).totalDegree ≤ D)
    (hm : ∀ i ∈ s, simplexMass (p i) ≤ H)
    (he : ∀ i ∈ s, ∀ x, eval (v x) (p i) = f i x) :
    ∃ q : MvPolynomial σ ℂ, q.totalDegree ≤ (M+1)*D ∧
      simplexMass q ≤ s.card * (A * H * (max 1 ((Fintype.card σ : ℝ)*B*D))^M) ∧
      ∀ x, ‖eval (v x) q - L x‖ ≤ A * (1/2)^M := by
  obtain ⟨q, hdeg, hmass, hval⟩ := principal_truncation V hb (mul_nonneg ha hh)
    hv hd s p n c hp analytic.order (fun i hi =>
      mul_le_mul (analytic.coeff i hi) (hm i hi) (simplexMass_nonneg _) ha)
  have hiter (i : ι) (hi : i ∈ s) (k : ℕ) :
      (fun x => eval (v x) (principalDeriv V (p i) k)) = (d^[k]) (f i) := by
    induction k with
    | zero => exact funext (he i hi)
    | succ k ih =>
      funext x
      rw [principalDeriv, chain, ih, Function.iterate_succ_apply']
  refine ⟨q, hdeg, hmass, fun x => ?_⟩
  rw [hval, Finset.sum_congr rfl (fun i hi =>
    congrArg (fun w => c i * w) (congrFun (hiter i hi (n i)) x))]
  exact analytic.error x

end Q484.Height
