import Q484.Crystal.ExceptionNeroSpecialN7FourNat
import Q484.Crystal.AffineChart

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7AffineValues
    (red : M ⥤ Over (Spec (.of L))) {S T : M} (f : S ⟶ T)
    {Y : Over (Spec (.of L))} [GrpObj Y]
    (m : red.obj S ≅ Y) (n : red.obj T ≅ Y)
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative W.Point)
    (ζ j : traceEndRing W) (l : Fin 4)
    (origin : ∀ P : U ⟶ red.obj S, (pt (P ≫ m.hom)).toAdd = 0 →
      (pt (P ≫ red.map f ≫ n.hom)).toAdd = 0)
    (kernel : ∀ P : U ⟶ red.obj S, (pt (P ≫ m.hom)).toAdd ≠ 0 →
      ((pt (P ≫ red.map f ≫ n.hom)).toAdd = 0 ↔
        (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ m.hom)).toAdd = 0))
    (coords : ∀ P : U ⟶ red.obj S, (pt (P ≫ m.hom)).toAdd ≠ 0 →
      (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ m.hom)).toAdd ≠ 0 →
      ∀ b, affineCoords W (pt (P ≫ red.map f ≫ n.hom)).toAdd b =
        affineCoords W ((firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ m.hom)).toAdd) b) :
    ∀ P : U ⟶ red.obj S, (pt (P ≫ red.map f ≫ n.hom)).toAdd =
      (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ m.hom)).toAdd := by
  intro P
  by_cases h : (pt (P ≫ m.hom)).toAdd = 0
  · rw [origin P h, h, map_zero]
  by_cases hz : (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ m.hom)).toAdd = 0
  · exact ((kernel P h).mpr hz).trans hz.symm
  exact affineCoords_inj W (mt (kernel P h).mp hz) hz (funext (coords P h hz))

#print axioms specialN7AffineValues
end Q484.Crystal.NeroFirstCopy
