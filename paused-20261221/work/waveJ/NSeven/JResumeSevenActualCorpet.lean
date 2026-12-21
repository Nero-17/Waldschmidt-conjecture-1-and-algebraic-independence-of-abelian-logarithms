import JResumeSevenTranslation
import JLGeoCorpetDistance
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem resume_seven_actual_chart (p : ℕ) [Fact p.Prime]
    {I : Type} [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L]  [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    {A : AbelianVariety M} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (f : A.variety.left ⟶ space I M) [IsClosedImmersion f]
    (hf : f ≫ projection I M = A.variety.hom)
    (i : I)
    (haff : IsAffineOpen (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i))) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)))
    (gen : Function.Surjective (MvPolynomial.aeval (R := M) X))
    (δ : ℝ) (hδ : 0 < δ) 
    (distance : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (d : A.pointsOver L → ℝ) (C : ℝ),
      (∀ (P : A.pointsOver L), (∃ m : ℕ, 0 < m ∧ m • P = 0) →
        ∀ (hj : inChart (P.toMul.left ≫ f) j),
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        0 ≤ d P ∧ d P ≤ C * ‖affineCoord (P.toMul.left ≫ f) j hj i‖) ∧
      (∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        (∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1) →
        Tendsto (fun n => d (P n)) atTop (𝓝 0) →
        ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i))
    {D : Type} [Field D] [Algebra ℚ_[p] D] [Algebra.IsAlgebraic ℚ_[p] D]
    (embed : D →ₐ[ℚ_[p]] L) (hdense : DenseRange embed) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < δ ∧
    (∀ x y : Fin n → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x + y) = e x + e y) ∧ ∀ (T : E.ambientPoints L) (N : ℕ), 
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)),
      ∃ b : σ → (Fin n → ℕ) → L, (∀ s : ℝ, 0 ≤ s → s ≤ r → ∀ j m, ‖b j m‖ * s ^ (∑ k, m k) ≤ B) ∧
        ∀ j, (∀ m, ‖b j m‖ * r ^ (∑ k, m k) ≤ B * (1 / 2 : ℝ) ^ (∑ k, m k)) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b j m * ∏ k, z k ^ m k‖) ∧
        ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (T + e z).toMul (hm z hz) (X j) =
          ∑' m, b j m * ∏ k, z k ^ m k := by
  have dense : Dense {z : L | IsAlgebraic ℚ_[p] z} := by
    have h : Dense (Set.range embed) := hdense
    apply h.mono
    rintro _ ⟨x, rfl⟩
    have hx : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    exact (hx.map embed).isAlgebraic
  exact resume_seven_translation_family p L M E c hc e he he0 ha hd han f hf i haff X gen
    δ hδ (corpetReduction_of_chart_distance distance) dense
end
end Q484.AddGauss
