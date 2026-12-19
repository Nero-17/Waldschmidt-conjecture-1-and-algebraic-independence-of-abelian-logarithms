import Q484.Crystal.ExceptionNeroSpecialN7LiftSource23
import Q484.Crystal.TraceResidueMap

open CategoryTheory MonoidalCategory AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
universe u v

theorem specialN7ResidueSrc23
    {B F L : Type} [CommRing B] [Field F] [Field L]
    (i : B →+* F) (r : B →+* L)
    (W : WeierstrassCurve F) (D : WeierstrassCurve L)
    (reduce : W.toAffine.Point → D.toAffine.Point)
    (hr : TracePointResidue i r W D reduce)
    {C : Type u} [Category.{v} C]
    (red : C ⥤ Over (Spec (.of L))) {R S : C}
    {X : Over (Spec (.of L))} (sm : red.obj S ≅ X)
    (base : 𝟙_ (Over (Spec (.of L))) ⟶ red.obj R)
    (liftS : W.toAffine.Point → (R ⟶ S))
    (read : (𝟙_ (Over (Spec (.of L))) ⟶ X) → D.toAffine.Point)
    (actual : TracePointResidue i r W D
      (fun z => read ((base ≫ red.map (liftS z)) ≫ sm.hom))) :
    let point := fun P : 𝟙_ (Over (Spec (.of L))) ⟶ red.obj S => read (P ≫ sm.hom)
    ∀ z, point (base ≫ red.map (liftS z)) = reduce z := by
  intro point z
  exact congrFun (TracePointResidue.unique i r actual hr) z

#print axioms specialN7ResidueSrc23
end Q484.Crystal.NeroFirstCopy
