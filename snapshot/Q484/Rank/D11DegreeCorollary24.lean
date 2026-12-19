import Q484.Rank.D11ProductCorollary23
import Q484.Rank.D11Degree24

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- Milne AV §§8,12 in the orientation used for the rational power.
The degree is read on the same addition isogeny as its inverse relation. -/
def d11MilneIsogeny24 (P : AbelianVariety ℚ) : Prop :=
  ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
    IsClosedImmersion i.left →
    ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
      (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
      (_h : IsLimit (BinaryFan.mk q t))
      (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
      let a := (q ≫ i) * (t ≫ k)
      IsFinite a.left ∧ Flat a.left ∧ Surjective a.left ∧
      ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u) (y : P.variety.left),
        a ≫ u = W.multiplication (a.left.finrank y)
end Q484.Rank

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2600000

theorem d11DegreeCorollary24 (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A) (desc : d11ClosedDescent A)
    [Module.Finite ℤ A.points]
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      d11ClosedDescent P ∧ d11MilneIsogeny24 P) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  apply d11ProductCorollary23 refs flux seed A simple desc
  intro P π hπ h
  have data := powers P π hπ h
  exact ⟨data.1, d11ProductDegree24 P data.2⟩

#print axioms d11DegreeCorollary24
end Q484.Main
