import Q484.Rank.D11ProductCorollary23
import Q484.Rank.D11ProductDataCone23

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3200000

/-- Both inputs are taken on the specified rational power. The restriction
and the inverse relation use one binary fan and one addition morphism. -/
theorem d11ConeCorollary23 (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A) (desc : d11ClosedDescent A)
    [Module.Finite ℤ A.points]
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      d11ClosedDescent P ∧
      ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
        IsClosedImmersion i.left →
        ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
          (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
          (h : IsLimit (BinaryFan.mk q t))
          (a : W.variety ⟶ P.variety) (u : P.variety ⟶ W.variety)
          (_ha : IsMonHom a) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
          BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety) ≫ a = i ∧
          a ≫ u = W.multiplication n) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  apply d11ProductCorollary23 refs flux seed A simple desc
  intro P π hπ h
  have data := powers P π hπ h
  exact ⟨data.1, d11ProductDataCone23 P data.2⟩

#print axioms d11ConeCorollary23
end Q484.Main
