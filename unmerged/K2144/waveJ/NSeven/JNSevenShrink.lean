import N7LocalGauss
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

theorem n7_local_shrink (p : ℕ) [Fact p.Prime]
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
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i) ≤ V)
    (haff : IsAffineOpen V) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := M) X))
    (δ : ℝ) (hδ : 0 < δ) (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < δ ∧ ∀ (T : E.ambientPoints L) (N : ℕ), 
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
      ∀ j, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B * (1 / 2 : ℝ) ^ (∑ k, m k)) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval V (T + e z).toMul (hm z hz) (X j) =
          ∑' m, b m * ∏ k, z k ^ m k := by
  obtain ⟨B,r,hB,hr,H⟩ := n7_local_gauss p L M E c hc e he he0 ha hd han f hf i V hV haff X gen cor dense
  let t := min (δ / 2) (r / 2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht₂ : t ≤ r / 2 := min_le_right _ _
  have htr : t ≤ r := by linarith
  refine ⟨B,t,hB,ht,lt_of_le_of_lt (min_le_left _ _) (by linarith),?_⟩
  intro T N hp hT hi
  obtain ⟨hm,hx⟩ := H T N hp hT hi
  refine ⟨fun z hz => hm z (hz.trans htr),?_⟩
  intro j
  obtain ⟨b,hb,hz⟩ := hx j
  refine ⟨b,?_,fun z h => hz z (h.trans htr)⟩
  intro m
  have hle : t ≤ r * (1 / 2 : ℝ) := by linarith
  calc
    _ ≤ ‖b m‖ * (r * (1 / 2 : ℝ)) ^ (∑ k, m k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hle _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb m) (by positivity)

end
end Q484.AddGauss
