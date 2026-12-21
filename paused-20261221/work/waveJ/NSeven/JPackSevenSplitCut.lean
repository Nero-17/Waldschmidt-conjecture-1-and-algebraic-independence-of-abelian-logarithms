import JPackSevenSplitTranslation
import JPackSevenUltra
import JPackSevenDivision
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem pack_seven_split_truncation (p : ℕ) [Fact p.Prime]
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
      ∀ (l : Fin n → L), ‖l‖ ≤ r / 2 → ∀ (N j : ℕ), ¬ p ∣ N →
      ∀ Y : E.ambientPoints L, N • Y = j • e l →
      ∀ z : Fin n → L, z = j • ((N : L)⁻¹ • l) →
      N • (Y - e z) = 0 ∧
      (inChart ((E.project _ (Y - e z)).toMul.left ≫ f) i →
      ∃ hm : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)),
      ∃ b : σ → (Fin n → ℕ) → L, (∀ a m, ‖b a m‖ * r ^ (∑ k, m k) ≤ B) ∧
        ∀ a, Summable (fun m => ‖b a m * ∏ k, z k ^ m k‖) ∧
          ∀ J : ℕ, ‖ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) Y.toMul hm (X a) -
            ∑ m ∈ Q484.PackSeven.powerBox n J, b a m * ∏ k, z k ^ m k‖ ≤ B * (1/2 : ℝ)^J) := by
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨B,r,hB,hr,hrδ,hadd,hfam⟩ :=
    resume_seven_translation_family p L M E c hc e he he0 ha hd han f hf i haff X gen δ hδ cor dense
  refine ⟨B,r,hB,hr,hrδ,?_⟩
  intro l hl N j hN Y hY z hz
  have hs : ‖z‖ ≤ r / 2 ∧ N • (Y - e z) = 0 := by
    rw [hz]
    exact Q484.PackSeven.split_division e (r/2) he0
      (fun x y hx hy => hadd x y (by linarith) (by linarith)) l hl N j hN Y hY
  refine ⟨hs.2, ?_⟩
  intro hchart
  obtain ⟨hm,b,hb,hev⟩ := hfam (Y - e z) N hN hs.2 hchart
  have hz' : ‖z‖ ≤ r := by linarith [hs.1]
  have hactual : ∃ hm' : (Y - e z + e z).toMul.left (⊥ : PrimeSpectrum L) ∈
      (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)), ∀ a,
      Summable (fun m => ‖b a m * ∏ k, z k ^ m k‖) ∧
      ambientEval (E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U M i)) (Y - e z + e z).toMul hm' (X a) =
        ∑' m, b a m * ∏ k, z k ^ m k :=
    ⟨hm z hz', fun a => (hev a).2 z hz'⟩
  rw [sub_add_cancel] at hactual
  obtain ⟨hm',h⟩ := hactual
  refine ⟨hm',b,hb r hr.le le_rfl,?_⟩
  intro a
  refine ⟨(h a).1, ?_⟩
  intro J
  rw [(h a).2]
  exact Q484.PackSeven.power_box_tail J (b a) z r B hB.le (hb r hr.le le_rfl a) hs.1 (h a).1

end
end Q484.AddGauss
