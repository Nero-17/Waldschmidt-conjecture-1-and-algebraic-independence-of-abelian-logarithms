import Q484.Geometry.AmbientGroup
import JKStandard
import JPNSevenRadius
import JPNSevenOutputs
import JNSevenShrink
import Q484.Corpet25.Model
import Q484.AddGauss.LocalField

import Q484.AddBounds.Fixed

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem n7_standard_chart_normalized (p : ℕ) [Fact p.Prime]
    {I : Type} [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L]  [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    {A : AbelianVariety M} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (l : OpenPartialHomeomorph (E.ambientPoints L) (Fin n → L)) (hl : (0 : (E.ambientPoints L)) ∈ l.source)
    (m : ℕ) (q : L) (hq : q ≠ 0) (hsmall : ‖q‖ < 1)
    (u : (E.ambientPoints L) → (Fin n → L)) (hu : u 0 = 0)
    (lim : ∀ᶠ x in 𝓝 (0 : (E.ambientPoints L)), Tendsto (fun k : ℕ => (q ^ k)⁻¹ • u (m ^ k • x)) atTop (𝓝 (l x)))
    (quad : ∀ᶠ z in 𝓝 (0 : (E.ambientPoints L) × (E.ambientPoints L)), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      ‖u (m ^ k • z.1 + m ^ k • z.2) - (u (m ^ k • z.1) + u (m ^ k • z.2))‖ ≤ C * (‖q‖ ^ k) ^ 2)
    (e : (Fin n → L) → (E.ambientPoints L)) (inv : ∀ᶠ x in 𝓝 (0 : (Fin n → L)), e x ∈ l.source ∧ l (e x) = x)
    (B : ℝ) (hb : ∀ᶠ z in 𝓝 (0 : Fin n → L), ‖E.ambientCoord c (e z) - z‖ ≤ B * ‖z‖ ^ 2)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (f : A.variety.left ⟶ space I M) [IsClosedImmersion f]
    (hf : f ≫ projection I M = A.variety.hom)
    (i : I)
    (haff : IsAffineOpen (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i))) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)))
    (gen : Function.Surjective (MvPolynomial.aeval (R := M) X))
    (δ : ℝ) (hδ : 0 < δ) (cor : corpetReduction) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < δ ∧ ∀ (T : E.ambientPoints L) (N : ℕ), 
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)),
      ∀ j, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B * (1 / 2 : ℝ) ^ (∑ k, m k)) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (T + e z).toMul (hm z hz) (X j) =
          ∑' m, b m * ∏ k, z k ^ m k := by
  letI : ContinuousAdd (E.ambientPoints L) :=
    ⟨fieldPoint_mul_continuous L E.total⟩
  obtain ⟨_,he,he0,ha⟩ := n7_exp_from_normalized l hl m q hq hsmall u hu lim quad e inv
  have hd := n7_quad_identity_deriv (K := L) (E.ambientCoord c ∘ e) B hb
  exact n7_standard_chart p L M E c hc e he he0 ha hd han f hf i haff X gen δ hδ cor dense
end
end Q484.AddGauss
