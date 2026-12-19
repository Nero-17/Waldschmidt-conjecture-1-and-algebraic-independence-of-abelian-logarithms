import Q484.Crystal.ExceptionNeroSpecialN7LiftRead23

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7RedDiagram23
    (red : M ⥤ Over (Spec (.of L))) {D S T : M} (f : S ⟶ T)
    {Y : Over (Spec (.of L))} [GrpObj Y] (n : red.obj T ≅ Y)
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative W.Point)
    {A B G H : Type} (r : A → G) (s : B → H) (q : A → B)
    (dst : H → W.Point) (point : (U ⟶ red.obj S) → G)
    (inj : Function.Injective point)
    (base : U ⟶ red.obj D)
    (liftS : A → (D ⟶ S)) (liftT : B → (D ⟶ T))
    (lift_comp : ∀ z, liftS z ≫ f = liftT (q z))
    (source : ∀ z, point (base ≫ red.map (liftS z)) = r z)
    (target : ∀ w, (pt (base ≫ red.map (liftT w) ≫ n.hom)).toAdd = dst (s w)) :
    ∀ P z, r z = point P →
      (pt (P ≫ red.map f ≫ n.hom)).toAdd = dst (s (q z)) := by
  intro P z hz
  have hP : base ≫ red.map (liftS z) = P := inj ((source z).trans hz)
  rw [← hP, Category.assoc, ← Category.assoc (red.map (liftS z)) (red.map f),
    ← Functor.map_comp, lift_comp z]
  exact target (q z)

#print axioms specialN7RedDiagram23
end Q484.Crystal.NeroFirstCopy
