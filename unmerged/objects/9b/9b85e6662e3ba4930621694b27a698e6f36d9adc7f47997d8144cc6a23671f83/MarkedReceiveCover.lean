import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedTransport
import Q484.HeightFull.VectorGridX

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
  {B : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
local notation "src" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "tgt" => Over.mk (fieldSpecMap K F)

theorem markedReceiveCover {g₂ g₃ : K}
    (φ₀ : schemePoints B src →+ (markedShort g₂ g₃).Point)
    (aff : schemePoints B tgt →+ ((markedShort g₂ g₃).baseChange F).Point)
    (i₀ : Function.Injective φ₀) (iF : Function.Injective aff)
    (sur : Function.Surjective φ₀)
    (hx : ∀ a, markedX (aff (restrictPoints B (fieldPointArrow K F) a)) =
      algebraMap K F (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints B (fieldPointArrow K F) a)) =
      algebraMap K F (markedY (φ₀ a))) :
    let φ := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).toAddMonoidHom.comp aff
    ∀ a, markedMapPoint (algebraMap K F) g₂ g₃ a ∈ Set.range φ := by
  intro φ a
  obtain ⟨x,rfl⟩ := sur a
  refine ⟨restrictPoints B (fieldPointArrow K F) x,?_⟩
  exact markedOrbitMapNatural φ₀ φ i₀
    ((markedTransport (vectorGridShort (L:=F) g₂ g₃)).injective.comp iF)
    (fun y => (markedTransport_x _ _).trans (hx y))
    (fun y => (markedTransport_y _ _).trans (hy y)) x

#print axioms markedReceiveCover
end Q484.HeightFull
