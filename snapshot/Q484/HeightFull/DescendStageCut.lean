import Q484.HeightFull.DescendStageFinish
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 170000
set_option maxRecDepth 5500

theorem descendStageCut {K I J R : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    [CommRing R] {i m : actionRankIndex K} (f : R →+* actionRankRing i) (h : i ≤ m)
    {T : Scheme.{0}} (u : Spec (.of (actionRankRing m)) ⟶ T)
    (X Y : Over T) [Flat X.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    [GrpObj ((Over.pullback u).obj X)] [IsCommMonObj ((Over.pullback u).obj X)]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (c : schemeTorus K J ⟶ G)
    (Z : Over (Spec (.of R))) {n : ℕ} (V : Fin n → Z.left.Opens) :
    let F := Over.pullback u
    ∀ (q : F.obj X ⟶ (∏ᶜ fun _ : I => F.obj Y)) [Flat q.left] [IsSeparated q.left]
      [QuasiCompact q.left] [LocallyOfFiniteType q.left]
      (s : (∏ᶜ fun _ : I => F.obj Y).left ⟶ Z.left)
      (_ : s ≫ Z.hom = (∏ᶜ fun _ : I => F.obj Y).hom ≫ Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)))
      (lift : ∀ a, (s ⁻¹ᵁ V a).toScheme ⟶ (F.obj X).left)
      (_ : ∀ a, lift a ≫ q.left = (s ⁻¹ᵁ V a).ι)
      (incl : schemeTorus (actionRankRing m) J ⟶ F.obj X)
      (e : G ≅ (Over.pullback (descendTailBase m)).obj (F.obj X)) [IsMonHom e.hom]
      (d : B ≅ (Over.pullback (descendTailBase m)).obj (F.obj Y)) [IsMonHom d.hom]
      (_ : ∀ a, (arrow ≫ Pi.π (fun _ : I => B) a) ≫ d.hom =
        e.hom ≫ (Over.pullback (descendTailBase m)).map (q ≫ Pi.π (fun _ : I => F.obj Y) a))
      (_ : letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
           c ≫ e.hom = torusLift (actionRankRing m) K J ≫ (Over.pullback (descendTailBase m)).map incl)
      (_ : letI := actionRankPi I (F.obj Y)
           let H := Over.pullback (descendTailBase m)
           IsPullback (H.map incl) (H.map (lineBase _)) (H.map q)
             (H.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => F.obj Y)))),
    ∃ (r : actionRankIndex K) (hr : i ≤ r),
      letI : Algebra (actionRankRing r) K := (actionRankIn r).toAlgebra
      ActionRankLocalStage G B arrow c Z V ((actionRankTransition hr).comp f) := by
  intro F q flat sep qc ft s hs lift hl incl e he d hd hp ht ker
  haveI : IsProper (F.obj Y).hom := show IsProper (pullback.snd Y.hom u) from inferInstance
  haveI : Smooth (F.obj Y).hom := show Smooth (pullback.snd Y.hom u) from inferInstance
  haveI : GeometricallyConnected (F.obj Y).hom := show GeometricallyConnected (pullback.snd Y.hom u) from inferInstance
  haveI : Flat (F.obj X).hom := show Flat (pullback.snd X.hom u) from inferInstance
  haveI : IsSeparated (F.obj X).hom := show IsSeparated (pullback.snd X.hom u) from inferInstance
  haveI : LocallyOfFiniteType (F.obj X).hom := show LocallyOfFiniteType (pullback.snd X.hom u) from inferInstance
  exact descendStageFinish f h arrow c q Z V s hs lift hl incl e d hp ht ker

#print axioms descendStageCut
end Q484.HeightFull
