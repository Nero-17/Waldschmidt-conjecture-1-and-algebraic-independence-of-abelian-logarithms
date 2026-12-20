import Q484.HeightFull.DescendOverTail
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 150000

def descendSquare {S T B : Scheme.{0}} {X Y : Over S} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) : Prop :=
  ∃ d : (Over.pullback t).obj X ⟶ (Over.pullback t).obj Y,
    (Over.pullback k).map d ≫ (goodOpenIso Y t k b h).hom =
      (goodOpenIso X t k b h).hom ≫ a

theorem descendSystemSquare {I : Type} [Preorder I] {S : Scheme.{0}}
    (D : Iᵒᵖ ⥤ Scheme.{0}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (b : c.pt ⟶ S) (hb : ∀ i, c.π.app i ≫ t.app i = b)
    {X Y : Over S} (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) (j : I)
    (ha : descendSystemAt D t c b hb (X := X) (Y := Y) a j) :
    descendSquare (X := X) (Y := Y) (hb (.op j)) a := ha

theorem descendToSquare {K : Type} [Field K] [NumberField K] (i j : actionRankIndex K)
    {X Y : Over (Spec (.of (actionRankRing i)))}
    (a : (Over.pullback (descendTailBase i)).obj X ⟶ (Over.pullback (descendTailBase i)).obj Y)
    (ha : descendOverAt i (X := X) (Y := Y) a j) :
    descendSquare (X := X) (Y := Y) (descendNextComm i j) a :=
  descendSystemSquare (I := actionRankIndex K) (S := Spec (.of (actionRankRing i)))
    (descendTailDiagram i) (descendTailStructure i) (descendTailCone i)
    (descendTailBase i) (descendTailCompatible i) (X := X) (Y := Y) a j ha

#print axioms descendToSquare
end Q484.HeightFull
