import JKStandard
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem resume_seven_translation_family (p : ℕ) [Fact p.Prime]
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
    (δ : ℝ) (hδ : 0 < δ) (cor : corpetReduction) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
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
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ha
  obtain ⟨B, r, hB, hr, hlt, family⟩ :=
    n7_standard_chart p L M E c hc e he he0 ha hd han f hf i haff X gen
      (min δ ε) (lt_min hδ hε) cor dense
  refine ⟨B, r, hB, hr, (lt_min_iff.mp hlt).1, ?_, ?_⟩
  · intro x y hx hy
    have hz : dist (x, y) (0 : (Fin n → L) × (Fin n → L)) < ε := by
      rw [dist_zero_right, Prod.norm_def]
      exact (max_le hx hy).trans_lt (lt_min_iff.mp hlt).2
    exact hball hz
  · intro T N hN hT hchart
    obtain ⟨hm, series⟩ := family T N hN hT hchart
    choose b hb using series
    refine ⟨hm, b, ?_, hb⟩
    intro s hs hsr j m
    calc
      ‖b j m‖ * s ^ (∑ k, m k) ≤ ‖b j m‖ * r ^ (∑ k, m k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr _) (norm_nonneg _)
      _ ≤ B * (1 / 2 : ℝ) ^ (∑ k, m k) := (hb j).1 m
      _ ≤ B := mul_le_of_le_one_right hB.le (pow_le_one₀ (by norm_num) (by norm_num))

end
end Q484.AddGauss
