import Q484.CrystalFull.JetModelRealMark
import Q484.CrystalFull.JetModelFortyWindow
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ : Type*} {K F : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
open scoped Classical in
def JetModelRealWindow (φ : F →+* K) (R : Subring K) [IsLocalRing R] (ℓ : ℕ)
    (slot : ι → τ) (c : Fin 5 → R) (dir : τ → Fin 5 → R) (C : Fin 5 → F) (D : τ → Fin 5 → F)
    (ρ : ℝ) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K) : Prop :=
    let i := R.subtype
    let A := fun t => (jetModelFive C (D t)).c₄ * Polynomial.C (12:F)⁻¹
    let B := fun t => (jetModelFive C (D t)).c₆ * Polynomial.C (216:F)⁻¹
    let J₀ := fun t => jetModelFive c (dir t)
    let a₁ := fun t => Polynomial.aeval (PowerSeries.X : PowerSeries R) (J₀ t).a₁
    let a₃ := fun t => Polynomial.aeval (PowerSeries.X : PowerSeries R) (J₀ t).a₃
    let b₂ := fun t => Polynomial.aeval (PowerSeries.X : PowerSeries R) (J₀ t).b₂
    let W := fun t => ((J₀ t).map (Polynomial.aeval (PowerSeries.X : PowerSeries R) :
      Polynomial R →ₐ[R] PowerSeries R).toRingHom).map (residue (PowerSeries R))
    let E₀ := fun t => (jetModelFive C (D t)).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    let E₁ := fun t => (jetModelFive C (D t)).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    ∀ n : τ → ℕ, (∀ t, 0 < n t) → (∀ t, ¬ ℓ ∣ n t) →
    ∃ (v₀ : ∀ t, killedBy (n t) (E₀ t).toAffine.Point ≃+ killedBy (n t) (W t).toAffine.Point)
      (v₁ : ∀ t, killedBy (n t) (E₁ t).toAffine.Point ≃+ killedBy (n t) (W t).toAffine.Point)
      (B₀ B₁ : ∀ t, (W t).toAffine.Point → K),
    (∀ t, JetModelSlopeLaw (W t) (E₀ t) (v₀ t) (B₀ t) ∧ JetModelSlopeLaw (W t) (E₁ t) (v₁ t) (B₁ t)) ∧
    ∀ T : ∀ j, (W (slot j)).toAffine.Point, (∀ j, n (slot j) • T j = 0) → (∀ j, T j ≠ 0) →
    ∃ x y b : ι → PowerSeries R,
    (∀ j, i (PowerSeries.constantCoeff (x j)) = affineCoords (E₀ (slot j)).toAffine (jetLabelPoint (v₀ (slot j)) (T j)) false ∧
          i (PowerSeries.constantCoeff (y j)) = affineCoords (E₀ (slot j)).toAffine (jetLabelPoint (v₀ (slot j)) (T j)) true ∧
          i (PowerSeries.constantCoeff (b j)) = B₀ (slot j) (T j)-(E₀ (slot j)).a₁/2 ∧
          e (x j) = affineCoords (E₁ (slot j)).toAffine (jetLabelPoint (v₁ (slot j)) (T j)) false ∧
          e (y j) = affineCoords (E₁ (slot j)).toAffine (jetLabelPoint (v₁ (slot j)) (T j)) true ∧
          e (b j) = B₁ (slot j) (T j)-(E₁ (slot j)).a₁/2) ∧
    ∀ (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (J : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F),
    let ξ := jetManySample ξi ξ₀ ξstar marked n₀ l
    let T := jetPointFamily (jetManyLongAt slot (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (slot j)).eval 0)/2) (fun j k => U (slot j) u e *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt slot e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (slot j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → (ℓ:ℝ) ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    let Q := jetManyTransport slot A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport slot A B f u H)))‖ ≤
      (2:ℝ)^(-40*P)
end Q484.CrystalFull
