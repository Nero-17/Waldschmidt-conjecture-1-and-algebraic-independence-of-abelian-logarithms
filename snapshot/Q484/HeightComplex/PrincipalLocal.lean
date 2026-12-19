import Q484.HeightComplex.PrincipalFW

noncomputable section
namespace Q484.Height.FW
open MvPolynomial Q484.Smooth Filter Topology

theorem localIteration {σ : Type} [Fintype σ]
    (v : ℂ → σ → ℂ) (V : σ → MvPolynomial σ ℂ)
    (p : MvPolynomial σ ℂ) (f : ℂ → ℂ) (z : ℂ)
    (chain : ∀ᶠ w in 𝓝 z, ∀ q : MvPolynomial σ ℂ,
      eval (v w) (∑ j, V j * pderiv j q) = deriv (fun y => eval (v y) q) w)
    (seedValue : ∀ᶠ w in 𝓝 z, eval (v w) p = f w) (n : ℕ) :
    ∀ᶠ w in 𝓝 z, eval (v w) (principalDeriv V p n) =
      ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[n]) f w := by
  induction n with
  | zero => exact seedValue
  | succ n ih =>
    filter_upwards [chain, ih.eventually_nhds] with w hw he
    rw [principalDeriv, hw, Function.iterate_succ_apply']
    apply Filter.EventuallyEq.deriv_eq
    exact he

/-- All sample points use the same polynomial. The path in the other
coordinates can depend on the sample. Only the germ of each path is used. -/
theorem hpolyLocal {P : Periods} {S : Finset ℂ} (fw : OneVariable P S) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ ∀ (L : ℂ → ℂ) (r B : ℝ),
    Hyp P S L r B → r ≤ r₀ → 1 ≤ B → ∀ M : ℕ, 1 ≤ M →
    ∀ (T σ : Type) [Fintype σ] (z₀ : T → ℂ) (v : T → ℂ → σ → ℂ)
      (V : σ → MvPolynomial σ ℂ) (p : Index → MvPolynomial σ ℂ)
      (d₀ D : ℕ) (b h H δ : ℝ), 0 ≤ b → 0 ≤ h →
    (∀ t, away P S (4*r) (z₀ t)) →
    (∀ t, ∀ᶠ w in 𝓝 (z₀ t),
      (∀ q : MvPolynomial σ ℂ,
        eval (v t w) (∑ j, V j * pderiv j q) = deriv (fun y => eval (v t y) q) w) ∧
      ∀ i ∈ terms S M, eval (v t w) (p i) = seed P i w) →
    (∀ j, simplexMass (V j) ≤ b) → (∀ j, (V j).totalDegree ≤ d₀) →
    (∀ i ∈ terms S M, (p i).totalDegree ≤ d₀) →
    (∀ i ∈ terms S M, simplexMass (p i) ≤ h) →
    (M+1)*d₀ ≤ D →
    (terms S M).card * (K * B * h * (max 1 ((Fintype.card σ : ℝ)*b*d₀))^M) ≤ H →
    K * B * (1/2)^M ≤ δ →
    ∃ q : MvPolynomial σ ℂ, q.totalDegree ≤ D ∧ simplexMass q ≤ H ∧
      ∀ t, ‖eval (v t (z₀ t)) q - L (z₀ t)‖ ≤ δ := by
  classical
  obtain ⟨K,r₀,hk,hr,ht⟩ := fw
  refine ⟨K,r₀,hk,hr,?_⟩
  intro L r B hL hsmall hB M hM T σ inst z₀ v V p d₀ D b h H δ hb hh
    hz hlocal hv hdeg hp hm hD hH hδ
  obtain ⟨c,hc,hu,he⟩ := ht L r B hL hsmall hB M hM
  have hn (i : Index) (hi : i ∈ terms S M) : order i ≤ M := by
    cases i with
    | none => exact Nat.zero_le _
    | some pair =>
      obtain ⟨u,j⟩ := pair
      have hj : j < M := by
        simp [terms] at hi
        grind
      simp only [order]
      omega
  have ha : 0 ≤ K * B := mul_nonneg (zero_le_one.trans hk) (zero_le_one.trans hB)
  have hcoeff (i : Index) (hi : i ∈ terms S M) :
      ‖normalized c i‖ * (order i).factorial * simplexMass (p i) ≤ K * B * h := by
    refine mul_le_mul ((laurent_signed_coeff (c i) (order i)).trans ?_)
      (hm i hi) (simplexMass_nonneg _) ha
    cases i with
    | none => exact hc
    | some pair =>
      obtain ⟨u,j⟩ := pair
      have hb' : 0 ≤ B := zero_le_one.trans hB
      exact (hu u j hi).trans ((mul_le_of_le_one_right hb'
        (pow_le_one₀ hL.small.1.le hL.small.2)).trans (le_mul_of_one_le_left hb' hk))
  obtain ⟨q,hq,hq',hval⟩ := principal_truncation V hb (mul_nonneg ha hh)
    hv hdeg (terms S M) p order (normalized c) hp hn hcoeff
  refine ⟨q,hq.trans hD,hq'.trans hH,fun t => ?_⟩
  have e (i : Index) (hi : i ∈ terms S M) :=
    (localIteration (v t) V (p i) (seed P i) (z₀ t)
      ((hlocal t).mono fun _ hw => hw.1) ((hlocal t).mono fun _ hw => hw.2 i hi)
      (order i)).self_of_nhds
  rw [hval, Finset.sum_congr rfl (fun i hi =>
    congrArg (fun w => normalized c i * w) (e i hi))]
  exact (he _ (hz t)).trans hδ

end Q484.Height.FW
