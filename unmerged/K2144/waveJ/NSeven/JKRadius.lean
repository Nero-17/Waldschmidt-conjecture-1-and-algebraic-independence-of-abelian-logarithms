import JNSevenAtlas
import N7LocalGauss

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000


theorem n7_atlas_closed_ball (p : ℕ) [Fact p.Prime]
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
    (V : I → E.total.left.Opens)
    (hV : ∀ i, E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i) ≤ V i)
    (haff : ∀ i, IsAffineOpen (V i)) {σ : I → Type} [∀ i, Fintype (σ i)]
    (X : ∀ i, σ i → Γ(E.total.left,V i))
    (gen : ∀ i, Function.Surjective (MvPolynomial.aeval (R := M) (X i)))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < δ ∧ ∀ i : I, ∀ (T : E.ambientPoints L) (N : ℕ), 
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V i,
      ∀ j : σ i, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval (V i) (T + e z).toMul (hm z hz) (X i j) =
          ∑' m, b m * ∏ k, z k ^ m k := by
  let P : I → ℝ → ℝ → Prop := fun i B r => ∀ (T : E.ambientPoints L) (N : ℕ), 
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V i,
      ∀ j : σ i, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval (V i) (T + e z).toMul (hm z hz) (X i j) =
          ∑' m, b m * ∏ k, z k ^ m k
  refine n7_uniform_atlas P ?_ ?_ δ hδ
  · intro i B r B' r' hB hr hle H T N hp ht hi
    obtain ⟨hm,hj⟩ := H T N hp ht hi
    refine ⟨fun z hz => hm z (hz.trans hle), ?_⟩
    intro j
    obtain ⟨b,hb,heval⟩ := hj j
    refine ⟨b,?_,fun z hz => heval z (hz.trans hle)⟩
    intro m
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hle _)
      (norm_nonneg (b m))).trans ((hb m).trans hB)
  · intro i
    exact n7_local_gauss p L M E c hc e he he0 ha hd han f hf i (V i) (hV i)
      (haff i) (X i) (gen i) cor dense

#print axioms n7_atlas_closed_ball
end
end Q484.AddGauss
