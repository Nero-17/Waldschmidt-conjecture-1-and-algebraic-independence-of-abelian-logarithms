import Q484.HeightFull.DescendGroupFromFiber
import Q484.HeightFull.DescendMulTransport
import Q484.HeightFull.DescendUnitTransport
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

theorem descendNextGroup {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    {W : Scheme.{0}} (X : Over W) [Flat X.hom] [IsSeparated X.hom]
    (u : Spec (.of (actionRankRing j)) ⟶ W) (a : Spec (.of K) ⟶ W)
    (h : descendTailBase j ≫ u = a)
    [GrpObj ((Over.pullback a).obj X)] [IsCommMonObj ((Over.pullback a).obj X)] :
    let F := Over.pullback u
    let H := Over.pullback (descendTailBase j)
    let B := Over.pullback a
    let e := fun Z => goodOpenIso Z u (descendTailBase j) a h
    ∀ (s : F.obj (𝟙_ (Over W)) ⟶ F.obj X) (r : F.obj X ⟶ F.obj X)
      (m : F.obj (X ⊗ X) ⟶ F.obj X),
    H.map s ≫ (e X).hom = (e (𝟙_ (Over W))).hom ≫ (Functor.Monoidal.εIso B).inv ≫ η[B.obj X] →
    H.map r ≫ (e X).hom = (e X).hom ≫ ι[B.obj X] →
    H.map m ≫ (e X).hom = (e (X ⊗ X)).hom ≫ (Functor.Monoidal.μIso B X X).inv ≫ μ[B.obj X] →
    ∃ (_ : GrpObj (F.obj X)) (_ : IsCommMonObj (F.obj X)), IsMonHom (e X).inv := by
  intro F H B e s r m hs hr hm
  have hf : Flat (F.obj X).hom := by
    change Flat (pullback.snd X.hom u)
    infer_instance
  have hp : IsSeparated (F.obj X).hom := by
    change IsSeparated (pullback.snd X.hom u)
    infer_instance
  have hi : (e X).inv ≫ H.map r = ι[B.obj X] ≫ (e X).inv := by
    rw [← cancel_mono (e X).hom,Category.assoc,hr,Iso.inv_hom_id_assoc,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  obtain ⟨g,c,mon,_⟩ := descendGroupFromFiber j (F.obj X) (e X).symm
    ((Functor.Monoidal.μIso F X X).hom ≫ m) r ((Functor.Monoidal.εIso F).hom ≫ s)
    (descendMulCompare X u _ a h m hm) hi (descendUnitTransport X u _ a h s hs)
  exact ⟨g,c,mon⟩

#print axioms descendNextGroup
end Q484.HeightFull
