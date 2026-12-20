import Q484.HeightFull.DescendKernelProj
import Q484.HeightFull.DescendKernelTorus
import Q484.HeightFull.DescendKernelEnd
import Q484.HeightFull.DescendSectionCoverEnd
import Q484.HeightFull.DescendSectionEnd
import Q484.HeightFull.ActionRankLocalizeLimit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 45000

theorem descendStageFinish {K I J R : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    [CommRing R] {i m : actionRankIndex K} (f : R →+* actionRankRing i) (h : i ≤ m)
    {X Y : Over (Spec (.of (actionRankRing m)))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    [Flat X.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (c : schemeTorus K J ⟶ G)
    (π : X ⟶ (∏ᶜ fun _ : I => Y)) [Flat π.left] [IsSeparated π.left]
    [QuasiCompact π.left] [LocallyOfFiniteType π.left]
    (Z : Over (Spec (.of R))) {n : ℕ} (V : Fin n → Z.left.Opens)
    (s : (∏ᶜ fun _ : I => Y).left ⟶ Z.left)
    (hs : s ≫ Z.hom = (∏ᶜ fun _ : I => Y).hom ≫ Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)))
    (lift : ∀ a, (s ⁻¹ᵁ V a).toScheme ⟶ X.left)
    (hsec : ∀ a, lift a ≫ π.left = (s ⁻¹ᵁ V a).ι)
    (incl : schemeTorus (actionRankRing m) J ⟶ X)
    (e : G ≅ (Over.pullback (descendTailBase m)).obj X)
    (d : B ≅ (Over.pullback (descendTailBase m)).obj Y)
    (hp : ∀ a, (arrow ≫ Pi.π (fun _ : I => B) a) ≫ d.hom =
      e.hom ≫ (Over.pullback (descendTailBase m)).map (π ≫ Pi.π (fun _ : I => Y) a))
    (ht : letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
          c ≫ e.hom = torusLift (actionRankRing m) K J ≫ (Over.pullback (descendTailBase m)).map incl)
    (ker : letI := actionRankPi I Y
           let F := Over.pullback (descendTailBase m)
           IsPullback (F.map incl) (F.map (lineBase _)) (F.map π)
             (F.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y))))
    (he : ∀ j, IsMonHom (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm m j)).symm).hom)
    (hd : ∀ j, IsMonHom (d ≪≫ (goodOpenIso Y _ _ _ (descendNextComm m j)).symm).hom) :
    ∃ (r : actionRankIndex K) (hr : i ≤ r),
      letI : Algebra (actionRankRing r) K := (actionRankIn r).toAlgebra
      ActionRankLocalStage G B arrow c Z V ((actionRankTransition hr).comp f) := by
  haveI : IsProper (∏ᶜ fun _ : I => Y).hom := actionRankProperPower Y I
  obtain ⟨j,hj⟩ := (descendKernelEnd m π incl ker).exists
  letI : Algebra (actionRankRing (m ⊔ j)) K := (actionRankIn (m ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing m) (actionRankRing (m ⊔ j)) :=
    (actionRankTransition (show m ≤ m ⊔ j from le_sup_left)).toAlgebra
  let F := Over.pullback (descendNext m j)
  let p := F.map π ≫ (descendProducts (descendNext m j) I Y).inv
  let b := (descendProducts (descendNext m j) I Y).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y).hom (descendNext m j) ≫ s
  let u := (torusBaseChangeIso (actionRankRing m) (actionRankRing (m ⊔ j)) J).hom ≫ F.map incl
  obtain ⟨l,hl⟩ := descendSectionEnd (descendNext m j) π s V lift hsec
  have hb := descendSectionCoverEnd (I := I) (descendNext m j) Y Z s _ _ hs
    (descendSectionBaseComp f h (show m ≤ m ⊔ j from le_sup_left))
  refine ⟨m ⊔ j, h.trans le_sup_left, ?_⟩
  intro P finish
  haveI : IsSeparated (F.obj X).hom := show IsSeparated (pullback.snd X.hom (descendNext m j)) from inferInstance
  haveI : Flat (F.obj X).hom := show Flat (pullback.snd X.hom (descendNext m j)) from inferInstance
  haveI : LocallyOfFiniteType (F.obj X).hom := show LocallyOfFiniteType (pullback.snd X.hom (descendNext m j)) from inferInstance
  haveI : IsProper (F.obj Y).hom := show IsProper (pullback.snd Y.hom (descendNext m j)) from inferInstance
  haveI : Smooth (F.obj Y).hom := show Smooth (pullback.snd Y.hom (descendNext m j)) from inferInstance
  haveI : GeometricallyConnected (F.obj Y).hom := show GeometricallyConnected (pullback.snd Y.hom (descendNext m j)) from inferInstance
  have hp0 := descendKernelProj (descendNextComm m j) π arrow e d hp
  have ht0 := descendKernelTorus m j e c incl ht
  exact @finish (F.obj X) (F.obj Y) _ _ _ _ _ _ _ _ p b hb l hl u
    (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm m j)).symm) (he j)
    (d ≪≫ (goodOpenIso Y _ _ _ (descendNextComm m j)).symm) (hd j)
    hp0 ht0 inferInstance inferInstance hj

#print axioms descendStageFinish
end Q484.HeightFull


