import Q484.JointCrystal.Entry75ComplexLift

namespace Q484.JointCrystal
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    (W₀ : WeierstrassCurve.Affine K) (reference : CurvePresentation W₀ L)
    (E : WeierstrassCurve L) [E.IsElliptic] (href : W₀.map (algebraMap K L) = E)

noncomputable def entry75LiftMap (W₀ : WeierstrassCurve.Affine K)
    (reference : CurvePresentation W₀ L) (E : WeierstrassCurve L) [E.IsElliptic]
    (href : W₀.map (algebraMap K L) = E) :
    E.toAffine.Point →+ Point ((W₀.baseChange L).baseChange ℂ) := by
  subst E
  exact curveComplexMap W₀ reference.A reference.b reference.c

theorem entry75LiftMap_injective : Function.Injective (entry75LiftMap W₀ reference E href) := by
  subst E
  exact curveComplexMap_injective W₀ reference.A reference.b reference.c

theorem entry75LiftNonzero (α : AddMonoid.End E.toAffine.Point)
    (f : AddMonoid.End (Point ((W₀.baseChange L).baseChange ℂ)))
    (hns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    (comm : ∀ x, f (entry75LiftMap W₀ reference E href x) =
      entry75LiftMap W₀ reference E href (α x)) : f ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := hns 0
  apply hx
  rw [zero_smul]
  apply entry75LiftMap_injective W₀ reference E href
  exact (comm x).symm.trans (by rw [h]; exact (map_zero (entry75LiftMap W₀ reference E href)).symm)

#print axioms entry75LiftNonzero
end Q484.JointCrystal

