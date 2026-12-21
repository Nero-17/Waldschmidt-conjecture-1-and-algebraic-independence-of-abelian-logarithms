import JPackSevenModelTranslation
import JPackSevenPrecision
import JPackSevenDivision
import JPackSevenSaturated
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

theorem model_division_translation (p : ℕ) [Fact p.Prime]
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
    (δ : ℝ) (hδ : 0 < δ) 
    (model : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I) (P : ℕ → A.pointsOver L),
      (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
      ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
      (∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1) →
      ∃ (R : CommRingCat.{0}) (φ : ℕ → R →+* valuationSubring p L)
        (π g : R) (ρ : ℝ), 0 < ρ ∧
        (∀ᶠ n in atTop, ‖(φ n π : L)‖ = ρ) ∧
        (∀ n, (φ n g : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) i) ∧
        ((∀ x ∈ JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => g))),
          Tendsto (fun n => reductionDistance p L (φ n x : L) (φ n x).property)
            atTop (𝓝 0)) → ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i))
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (ε : ℝ) (hε : 0 < ε) :
    ∃ B r : ℝ, ∃ J₀ : ℕ, 0 < B ∧ 0 < r ∧ r < δ ∧
    ∀ (i : I) (l : Fin n → L), ‖l‖ ≤ r →
    ∀ (N j : ℕ), ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = j • e l →
    ∀ z : Fin n → L, z = j • ((N : L)⁻¹ • l) →
      N • (Y - e z) = 0 ∧
      (inChart ((E.project _ (Y - e z)).toMul.left ≫ f) i →
      ∃ b : σ i → (Fin n → ℕ) → L,
      (∀ a m, ‖b a m‖ * r ^ (∑ k, m k) ≤ B * (1/2 : ℝ) ^ (∑ k, m k)) ∧
      ∀ w : Fin n → L, ‖w‖ ≤ r →
      ∃ hm : (Y + e w).toMul.left (⊥ : PrimeSpectrum L) ∈ (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)),
      ∀ a, let V := ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (Y + e w).toMul hm (X i a)
           V = ∑' m, b a m * ∏ k, (z + w) k ^ m k ∧ ‖V‖ ≤ B ∧
           ∀ J ≥ J₀, let S := ∑ m ∈ Q484.PackSeven.powerBox n J, b a m * ∏ k, (z + w) k ^ m k
                     ‖V - S‖ < ε ∧ (ε ≤ ‖V‖ → ‖S‖ = ‖V‖ ∧ S ≠ 0)) := by
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨B,r,hB,hr,hrδ,hfam⟩ :=
    saturated_model_translation p L M E c hc e he he0 ha hd han f hf haff σ X gen δ hδ model dense
  obtain ⟨J₀,hJ⟩ := Q484.PackSeven.truncation_precision (K := L) B ε hε
  refine ⟨B,r,J₀,hB,hr,hrδ,?_⟩
  intro i l hl N j hN Y hY z hz
  obtain ⟨hadd,htrans⟩ := hfam i
  have hs : ‖z‖ ≤ r ∧ N • (Y - e z) = 0 := by
    rw [hz]
    exact Q484.PackSeven.split_division e r he0 hadd l hl N j hN Y hY
  refine ⟨hs.2, ?_⟩
  intro hchart
  obtain ⟨hm,b,hb⟩ := htrans (Y - e z) N hN hs.2 hchart
  refine ⟨b,fun a => (hb a).1,?_⟩
  intro w hw
  have hzw := Q484.PackSeven.ball_add hs.1 hw
  have heq : Y + e w = (Y - e z) + e (z + w) := by
    rw [hadd z w hs.1 hw, ← add_assoc, sub_add_cancel]
  rw [heq]
  refine ⟨hm (z+w) hzw, ?_⟩
  intro a
  obtain ⟨_,hev,hval,hcut⟩ := (hb a).2 (z+w) hzw
  exact ⟨hev,hval,fun J h => hJ J h _ _ (hcut J)⟩

end
end Q484.AddGauss
