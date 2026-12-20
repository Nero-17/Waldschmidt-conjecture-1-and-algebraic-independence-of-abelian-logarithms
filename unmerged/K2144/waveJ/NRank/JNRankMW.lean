import Q484.Main.JointLogarithmsRank25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Crystal.NeroFirstCopy
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj

theorem jointLogarithmsRankOfMWGenerators
    (refs : ClassicalReferences)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    (generators : ∃ s : Finset A.points, AddSubgroup.closure (s : Set A.points) = ⊤)
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      d11MilneIsogeny24 P) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  obtain ⟨s, hs⟩ := generators
  have hspan : Submodule.span ℤ (s : Set A.points) = ⊤ := by
    apply top_unique
    intro x _
    have h : AddSubgroup.closure (s : Set A.points) ≤
        (Submodule.span ℤ (s : Set A.points)).toAddSubgroup :=
      by
        unfold AddSubgroup.closure
        apply sInf_le
        exact fun _ hx => Submodule.subset_span hx
    exact h (show x ∈ AddSubgroup.closure (s : Set A.points) by rw [hs]; trivial)
  letI : Module.Finite ℤ A.points := ⟨⟨s, hspan⟩⟩
  exact jointLogarithmsRank25 refs source boundary plane A simple milne

end Q484.Main
