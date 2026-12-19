import Q484.HeightFull.LineKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height

theorem descendKernelGenericSquare {S V : Scheme.{0}} (F : Over S ⥤ Over V)
    {X Y T : Over S} {G B A : Over V}
    (π : X ⟶ Y) (incl : T ⟶ X) (o : Over.mk (𝟙 S) ⟶ Y)
    {c : A ⟶ G} {arrow : G ⟶ B} {z : Over.mk (𝟙 V) ⟶ B}
    (ker : IsPullback c (lineBase A) arrow z)
    (t : A ≅ F.obj T) (e : G ≅ F.obj X)
    (v : Over.mk (𝟙 V) ≅ F.obj (Over.mk (𝟙 S))) (d : B ≅ F.obj Y)
    (htor : c ≫ e.hom = t.hom ≫ F.map incl)
    (hproj : arrow ≫ d.hom = e.hom ≫ F.map π)
    (hone : z ≫ d.hom = v.hom ≫ F.map o) :
    IsPullback (F.map incl) (F.map (lineBase T)) (F.map π) (F.map o) := by
  refine ker.of_iso t e v d htor ?_ hproj hone
  apply (cancel_mono v.inv).mp
  exact lineBase_unique _ _

#print axioms descendKernelGenericSquare
end Q484.HeightFull
