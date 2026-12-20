import Q484.HeightFull.GoodOpenSquare
import Q484.HeightFull.GoodOpenCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

theorem goodOpenSquareIso_kernel {U V T W : Scheme.{0}} {u : U ⟶ W} {k : T ⟶ U}
    {b : V ⟶ W} {t : T ⟶ V} (h : k ≫ u = t ≫ b)
    {G Dk : Over U} {Do : Over V} {X A : Over W} {Dh : Over T}
    (e : G ≅ (Over.pullback u).obj X) (c : Dk ⟶ G) (i : A ⟶ X)
    (mk : Dk ⟶ (Over.pullback u).obj A) (mo : Do ⟶ (Over.pullback b).obj A)
    (nk : Dh ⟶ (Over.pullback k).obj Dk) (no : Dh ⟶ (Over.pullback t).obj Do)
    (hc : c ≫ e.hom = mk ≫ (Over.pullback u).map i)
    (hh : nk ≫ (Over.pullback k).map mk ≫ (goodOpenSquareApp h A).hom =
      no ≫ (Over.pullback t).map mo) :
    nk ≫ (Over.pullback k).map c ≫ (goodOpenSquareIso h e).hom =
      no ≫ (Over.pullback t).map (mo ≫ (Over.pullback b).map i) := by
  have nat : (Over.pullback k).map ((Over.pullback u).map i) ≫ (goodOpenSquareApp h X).hom =
      (goodOpenSquareApp h A).hom ≫ (Over.pullback t).map ((Over.pullback b).map i) :=
    (goodOpenChange u k b t h).hom.naturality i
  change nk ≫ (Over.pullback k).map c ≫ (Over.pullback k).map e.hom ≫ (goodOpenSquareApp h X).hom = _
  rw [← Category.assoc ((Over.pullback k).map c), ← (Over.pullback k).map_comp, hc,
    (Over.pullback k).map_comp, Category.assoc ((Over.pullback k).map mk),
    (Over.pullback t).map_comp, nat, ← Category.assoc ((Over.pullback k).map mk),
    ← Category.assoc, hh, Category.assoc]

end Q484.Height
