import Q484.HeightFull.MarkedProjectionData

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
variable {L F I : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  {J : I → Type} {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
  [GrpObj B] [IsCommMonObj B] (D : MarkedProjectionData G B F J)
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))

theorem affineModel (φ : Tgt →+ WeierstrassCurve.Affine.Point (D.curve.baseChange F))
    (outside : (0 : Tgt).toMul.left (⊥ : PrimeSpectrum F) ∉ D.affineOpen)
    (chart : ∀ z : Tgt, ∀ x y h, φ z = WeierstrassCurve.Affine.Point.some x y h →
      ∃ hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ D.affineOpen,
        sectionValue D.affineOpen D.affineX z.toMul.left hz = x ∧
        sectionValue D.affineOpen D.affineY z.toMul.left hz = y)
    (inj : Function.Injective φ) : D.affine = ⇑φ := by
  funext z
  unfold affine hpSchemeAffine
  cases he : φ z with
  | zero =>
    have hz : z = 0 := inj (he.trans (map_zero φ).symm)
    subst z
    rw [dif_neg outside]
    rfl
  | some x y h =>
    obtain ⟨hz,hx,hy⟩ := chart z x y h he
    rw [dif_pos hz]
    congr 1

#print axioms affineModel
end Q484.Height.MarkedProjectionData
