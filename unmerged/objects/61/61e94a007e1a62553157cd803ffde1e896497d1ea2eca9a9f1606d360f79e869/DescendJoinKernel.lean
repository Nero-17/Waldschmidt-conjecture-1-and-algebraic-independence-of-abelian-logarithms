import Q484.HeightFull.DescendKernelTail
import Q484.HeightFull.ActionRankBaseKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000

theorem descendJoinKernelSquare {S V : Scheme.{0}} (F : Over S ⥤ Over V)
    {X Y T : Over S} {A B : Over V}
    {π : X ⟶ Y} {incl : T ⟶ X} {o : Over.mk (𝟙 S) ⟶ Y}
    (ker : IsPullback (F.map incl) (F.map (lineBase T)) (F.map π) (F.map o))
    (t : A ≅ F.obj T) (d : B ≅ F.obj Y)
    (v : Over.mk (𝟙 V) ≅ F.obj (Over.mk (𝟙 S)))
    (p : F.obj X ⟶ B) (z : Over.mk (𝟙 V) ⟶ B)
    (hp : p ≫ d.hom = F.map π) (hz : z ≫ d.hom = v.hom ≫ F.map o) :
    IsPullback (t.hom ≫ F.map incl) (lineBase A) p z := by
  refine ker.of_iso t.symm (Iso.refl _) v.symm d.symm ?_ ?_ ?_ ?_
  · simp
  · exact lineBase_unique _ _
  · simp [← hp]
  · rw [← cancel_mono d.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hz, Iso.inv_hom_id_assoc]

theorem descendJoinKernel {K J : Type} [Field K] [NumberField K] [Finite J]
    (i : actionRankIndex K) {X Y : Over (Spec (.of (actionRankRing i)))}
    [IsSeparated Y.hom] (π : X ⟶ Y) [Flat π.left] [IsSeparated π.left]
    [QuasiCompact π.left] [LocallyOfFiniteType π.left]
    (incl : schemeTorus (actionRankRing i) J ⟶ X) (o : Over.mk (𝟙 _) ⟶ Y)
    (ker : let F := Over.pullback (descendTailBase i)
           IsPullback (F.map incl) (F.map (lineBase _)) (F.map π) (F.map o)) :
    ∀ᶠ j in atTop, let F := Over.pullback (descendNext i j)
      ∀ {B : Over (Spec (.of (actionRankRing (i ⊔ j))))}
        (t : schemeTorus (actionRankRing (i ⊔ j)) J ≅ F.obj (schemeTorus (actionRankRing i) J))
        (d : B ≅ F.obj Y) (p : F.obj X ⟶ B) (z : Over.mk (𝟙 _) ⟶ B),
        p ≫ d.hom = F.map π →
        z ≫ d.hom = (Functor.Monoidal.εIso F).hom ≫ F.map o →
        ∀ h : (t.hom ≫ F.map incl) ≫ p = lineBase _ ≫ z,
          IsIso (pullback.lift (t.hom ≫ F.map incl) (lineBase _) h) := by
  refine (descendKernelTail i π incl o ker).mono ?_
  intro j hj F B t d p z hp hz h
  have sq := descendJoinKernelSquare F (π := π) (incl := incl) (o := o)
    hj t d (Functor.Monoidal.εIso F) p z hp hz
  exact actionRankBaseKernel (𝟭 _) p _ z _ h sq

#print axioms descendJoinKernel
end Q484.HeightFull
