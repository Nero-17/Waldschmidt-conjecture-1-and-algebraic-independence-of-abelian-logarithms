import JResumeSevenTranslation
import JPackSevenClosedBall
import JPackSevenWeil
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem atlas_translation_family (p : ℕ) [Fact p.Prime]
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
    (haff : ∀ i : I, IsAffineOpen (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)))
    (σ : I → Type) [∀ i, Fintype (σ i)]
    (X : ∀ i, σ i → Γ(E.total.left,E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)))
    (gen : ∀ i, Function.Surjective (MvPolynomial.aeval (R := M) (X i)))
    (δ : ℝ) (hδ : 0 < δ) (cor : corpetReduction) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < δ ∧ ∀ i : I,
    (∀ x y : Fin n → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x + y) = e x + e y) ∧
    ∀ (T : E.ambientPoints L) (N : ℕ),
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)),
      ∃ b : σ i → (Fin n → ℕ) → L, ∀ j,
        (∀ m, ‖b j m‖ * r ^ (∑ k, m k) ≤ B * (1 / 2 : ℝ) ^ (∑ k, m k)) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b j m * ∏ k, z k ^ m k‖) ∧
        ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (T + e z).toMul (hm z hz) (X i j) =
          ∑' m, b j m * ∏ k, z k ^ m k ∧
        ‖ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (T + e z).toMul (hm z hz) (X i j)‖ ≤ B ∧
        ∀ J : ℕ, ‖ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i))
          (T + e z).toMul (hm z hz) (X i j) -
          ∑ m ∈ Q484.PackSeven.powerBox n J, b j m * ∏ k, z k ^ m k‖ ≤ B * (1/2 : ℝ)^J := by
  classical
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  choose B r hB hr hlt hadd hfamily using fun i : I =>
    resume_seven_translation_family p L M E c hc e he he0 ha hd han f hf i (haff i)
      (X i) (gen i) δ hδ cor dense
  obtain ⟨bnd,s,hbnd,hs,hsδ,hall⟩ := Q484.PackSeven.common_finite_bounds hδ B r hr
  refine ⟨bnd,s,hbnd,hs,hsδ,?_⟩
  intro i
  obtain ⟨hBi,hri⟩ := hall i
  refine ⟨fun x y hx hy => hadd i x y (hx.trans hri) (hy.trans hri), ?_⟩
  intro T N hN hT hchart
  obtain ⟨hm,b,_,hev⟩ := hfamily i T N hN hT hchart
  refine ⟨fun z hz => hm z (hz.trans hri), b, ?_⟩
  intro j
  have hb (m : Fin n → ℕ) : ‖b j m‖ * s ^ (∑ k, m k) ≤ bnd * (1/2 : ℝ) ^ (∑ k, m k) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hri _) (norm_nonneg _)).trans
      (((hev j).1 m).trans (mul_le_mul_of_nonneg_right hBi (by positivity)))
  refine ⟨hb, ?_⟩
  intro z hz
  obtain ⟨hsum,heq⟩ := (hev j).2 z (hz.trans hri)
  refine ⟨hsum,heq,?_⟩
  rw [heq]
  exact Q484.PackSeven.closed_ball_series (b j) z s bnd hbnd.le hb hz hsum

end
end Q484.AddGauss
