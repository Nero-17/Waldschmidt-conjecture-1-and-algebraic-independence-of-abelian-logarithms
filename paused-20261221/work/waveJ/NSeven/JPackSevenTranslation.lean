import JResumeSevenTranslation
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem pack_seven_double_translation (p : ℕ) [Fact p.Prime]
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
      ∃ b : σ → (Fin n → ℕ) → L, (∀ s : ℝ, 0 ≤ s → s ≤ r → ∀ j m, ‖b j m‖ * s ^ (∑ k, m k) ≤ B) ∧
        ∀ x y : Fin n → L, ‖x‖ ≤ r / 2 → ‖y‖ ≤ r / 2 →
        ∃ hm : (T + e x + e y).toMul.left (⊥ : PrimeSpectrum L) ∈
          (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)), ∀ j,
        Summable (fun m => ‖b j m * ∏ k, (x k + y k) ^ m k‖) ∧
        ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (T + e x + e y).toMul hm (X j) =
          ∑' m, b j m * ∏ k, (x k + y k) ^ m k := by
  obtain ⟨B,r,hB,hr,hδr,hadd,hfam⟩ :=
    resume_seven_translation_family p L M E c hc e he he0 ha hd han f hf i haff X gen δ hδ cor dense
  refine ⟨B,r,hB,hr,hδr,hadd,?_⟩
  intro T N hN hT hchart
  obtain ⟨hm,b,hb,hb'⟩ := hfam T N hN hT hchart
  refine ⟨b,hb,?_⟩
  intro x y hx hy
  have hxy : ‖x + y‖ ≤ r := (norm_add_le x y).trans (by linarith)
  rw [add_assoc, ← hadd x y (by linarith) (by linarith)]
  exact ⟨hm _ hxy, fun j => (hb' j).2 _ hxy⟩

end
end Q484.AddGauss
