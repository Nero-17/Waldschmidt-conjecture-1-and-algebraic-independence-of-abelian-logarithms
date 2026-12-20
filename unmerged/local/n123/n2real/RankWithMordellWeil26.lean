import Q484.Main.JointLogarithmsRank25

namespace Q484.Main
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

/-- Specialize Mordell–Weil and the two isogeny inputs to the very same
variety and power used by descent. -/
theorem rankWithMordellWeil26
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points)
    (sections : ∀ P : AbelianVariety ℚ, d11MilneIsogeny24 P)
    (rank : ∀ (A : AbelianVariety ℚ) [Module.Finite ℤ A.points], d11ClosedSimple A →
      (∀ (P : AbelianVariety ℚ)
        (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
        (∀ i, IsMonHom (π i)) →
        IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
        d11MilneIsogeny24 P) →
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  letI : Module.Finite ℤ A.points := mw A
  exact rank A simple (fun P _ _ _ => sections P)

end Q484.Main

