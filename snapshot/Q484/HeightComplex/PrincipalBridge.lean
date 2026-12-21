import Q484.HeightComplex.PrincipalFW

noncomputable section
namespace Q484.Height.FW
open MvPolynomial Q484.Smooth

theorem hpoly {P : Periods} {S : Finset ℂ} (fw : OneVariable P S) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ ∀ (L : ℂ → ℂ) (r B : ℝ),
    Hyp P S L r B → r ≤ r₀ → 1 ≤ B → ∀ M : ℕ, 1 ≤ M →
    ∀ (T σ : Type) [Fintype σ] (z : T → ℂ), (∀ x, away P S (4*r) (z x)) →
    ∀ (d : (T → ℂ) → T → ℂ) (v : T → σ → ℂ)
      (V : σ → MvPolynomial σ ℂ) (p : Index → MvPolynomial σ ℂ)
      (d₀ D : ℕ) (b h H δ : ℝ), 0 ≤ b → 0 ≤ h →
    (∀ i ∈ terms S M, ∀ x,
      (d^[order i]) (fun y => seed P i (z y)) x =
      ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[order i]) (seed P i) (z x)) →
    (∀ q : MvPolynomial σ ℂ, ∀ x,
      eval (v x) (∑ j, V j * pderiv j q) = d (fun y => eval (v y) q) x) →
    (∀ j, simplexMass (V j) ≤ b) → (∀ j, (V j).totalDegree ≤ d₀) →
    (∀ i ∈ terms S M, (p i).totalDegree ≤ d₀) →
    (∀ i ∈ terms S M, simplexMass (p i) ≤ h) →
    (∀ i ∈ terms S M, ∀ x, eval (v x) (p i) = seed P i (z x)) →
    (M+1)*d₀ ≤ D →
    (terms S M).card * (K * B * h * (max 1 ((Fintype.card σ : ℝ)*b*d₀))^M) ≤ H →
    K * B * (1/2)^M ≤ δ →
    ∃ q : MvPolynomial σ ℂ, q.totalDegree ≤ D ∧ simplexMass q ≤ H ∧
      ∀ x, ‖eval (v x) q - L (z x)‖ ≤ δ := by
  obtain ⟨K,r₀,hk,hr,ht⟩ := toLaurent fw
  refine ⟨K,r₀,hk,hr,?_⟩
  intro L r B hL hsmall hB M hM T σ inst z hz d v V p d₀ D b h H δ hb hh
    hd chain hv hdeg hp hm he hD hH hδ
  obtain ⟨c,hc⟩ := ht L r B hL hsmall hB M hM T z hz d hd
  obtain ⟨q,hq,hq',herr⟩ := laurent_approximation V v _ d _ _ _ _
    (mul_nonneg (zero_le_one.trans hk) (zero_le_one.trans hB)) hb hh hc
    chain hv hdeg p hp hm he
  exact ⟨q,hq.trans hD,hq'.trans hH,fun x => (herr x).trans hδ⟩

end Q484.Height.FW
