import ShiftU4Intersection
import ShiftU4Index
import Q484.Unnumbered.Intrinsic

open Module Filter Q484.Unnumbered
namespace Q484.ShiftU4
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def originalIntegerCost {b : ℕ} {W : Submodule ℚ (Fin b → ℚ)}
    (v : Basis (Fin (finrank ℚ W)) ℤ (rationalIntegerPoints W)) : ℝ :=
  ∏ j, ‖fun i : Fin b => ((v j).val i : ℝ)‖

theorem u4ActualIntersectionBudget {η : ℝ} (hη : 0 < η) (b : ℕ) :
    0 < η / 2 ∧ ∀ᶠ D : ℝ in atTop,
    ∀ (W : Submodule ℚ (Fin b → ℚ)) (a : ℝ) (m k : ℕ)
      (S' : AddSubgroup ((Fin b → ℤ) ⧸ (reduceCoords b (m ^ k)).ker)),
      let N := m ^ k
      let quotientImage := (integralPart W).map (QuotientAddGroup.mk' (reduceCoords b N).ker)
      let reduced := (integralPart W).map (reduceCoords b N)
      let shift := 2 * a * k * finrank ℚ W
      let index : ℝ := (S' ⊔ quotientImage).index
      quotientImage.map (coordEquiv b N).toAddMonoidHom = reduced ∧
      Nat.card ((Fin b → ZMod N) ⧸ (S'.map (coordEquiv b N).toAddMonoidHom ⊔ reduced)) =
        (S' ⊔ quotientImage).index ∧
      ((∃ v : Basis (Fin (finrank ℚ W)) ℤ (rationalIntegerPoints W),
          D ^ (η + shift) * originalIntegerCost v ≤ index) →
        D ^ (η / 2 + shift) * ZLattice.covolume (realIntegerPoints W) ≤ index) ∧
      (D ^ (η + shift) * ZLattice.covolume (realIntegerPoints W) ≤ index →
        ∃ v : Basis (Fin (finrank ℚ W)) ℤ (rationalIntegerPoints W),
          D ^ (η / 2 + shift) * originalIntegerCost v ≤ index) := by
  obtain ⟨hp,hu⟩ := intrinsic_budget hη b
  refine ⟨hp,?_⟩
  filter_upwards [hu] with D hD
  intro W a m k S' N quotientImage reduced shift index
  obtain ⟨him,_,hcard⟩ := shiftU4Index W S'
  refine ⟨him,hcard,?_⟩
  obtain ⟨hd,hL,hr,e,he⟩ := standardIntersection W
  letI : DiscreteTopology (realIntegerPoints W) := hd
  letI : IsZLattice ℝ (realIntegerPoints W) := hL
  have h := hD (realIntegerPoints W) (realHull W).subtypeₗᵢ shift index
  rw [hr] at h
  constructor
  · rintro ⟨v,hv⟩
    apply h.1
    refine ⟨v.map e,?_⟩
    have eq : basisCost (realHull W).subtypeₗᵢ (v.map e) = originalIntegerCost v := by
      unfold basisCost originalIntegerCost
      apply Finset.prod_congr rfl
      intro j _
      apply congrArg (fun x : Fin b → ℝ => ‖x‖)
      funext i
      exact he (v j) i
    rwa [eq]
  · intro hv
    obtain ⟨v,hv'⟩ := h.2 hv
    refine ⟨v.map e.symm,?_⟩
    have eq : originalIntegerCost (v.map e.symm) = basisCost (realHull W).subtypeₗᵢ v := by
      unfold originalIntegerCost basisCost
      apply Finset.prod_congr rfl
      intro j _
      apply congrArg (fun x : Fin b → ℝ => ‖x‖)
      funext i
      have hc := he (e.symm (v j)) i
      rw [e.apply_symm_apply] at hc
      exact hc.symm
    rwa [eq]

#print axioms u4ActualIntersectionBudget
end
end Q484.ShiftU4
