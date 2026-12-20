import Q484.HeightFull.DescendStageRingTorus
import Q484.HeightFull.DescendKernelMon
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
set_option maxHeartbeats 52000

theorem descendStageIntro {K I J : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    (G B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    [GrpObj B₀] [IsCommMonObj B₀] (arrow : G ⟶ (∏ᶜ fun _ : I => B₀))
    (c : schemeTorus K J ⟶ G) {R₀ : Type} [CommRing R₀] (Z : Over (Spec (.of R₀)))
    {n : ℕ} (V : Fin n → Z.left.Opens) (j : actionRankIndex K)
    (base : R₀ →+* actionRankRing j) 
    (X Y : Over (Spec (.of (actionRankRing j)))) [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    [LocallyOfFiniteType X.hom]
    (π : X ⟶ (∏ᶜ fun _ : I => Y))
    (b : (∏ᶜ fun _ : I => Y).left ⟶ Z.left)
    (hover : b ≫ Z.hom = (∏ᶜ fun _ : I => Y).hom ≫ Spec.map (CommRingCat.ofHom base))
    (lift : ∀ j, (b ⁻¹ᵁ V j).toScheme ⟶ X.left)
    (sections : ∀ j, lift j ≫ π.left = (b ⁻¹ᵁ V j).ι)
    (incl : schemeTorus (actionRankRing j) J ⟶ X)
    (e₀ : G ≅ (Over.pullback (descendTailBase j)).obj X) [hm : IsMonHom e₀.hom]
    (d₀ : B₀ ≅ (Over.pullback (descendTailBase j)).obj Y) [hn : IsMonHom d₀.hom]
    (hproj : ∀ a, (arrow ≫ Pi.π (fun _ : I => B₀) a) ≫ d₀.hom = e₀.hom ≫
      (Over.pullback (descendTailBase j)).map (π ≫ Pi.π (fun _ : I => Y) a))
    (htor : letI : Algebra (actionRankRing j) K := (actionRankIn j).toAlgebra
            c ≫ e₀.hom = torusLift (actionRankRing j) K J ≫ (Over.pullback (descendTailBase j)).map incl)
    (sep : IsSeparated X.hom) (flat : Flat X.hom)
    (kernel : letI := actionRankPi I Y
              ∀ h : incl ≫ π = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)),
              IsIso (pullback.lift incl (lineBase _) h)) :
    letI : Algebra (actionRankRing j) K := (actionRankIn j).toAlgebra
    ActionRankLocalStage G B₀ arrow c Z V base := by
  letI : Algebra (actionRankRing j) K := (actionRankIn j).toAlgebra
  intro P done
  exact @done X Y _ _ _ _ _ _ _ _ π b hover lift sections incl e₀ hm d₀ hn hproj htor sep flat kernel

def descendStageTerm {K I J R : Type} [Field K] [NumberField K] [Finite I] [Finite J]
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
    (j : actionRankIndex K)
    (he : ∀ j, IsMonHom (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm m j)).symm).hom)
    (hd : ∀ j, IsMonHom (d ≪≫ (goodOpenIso Y _ _ _ (descendNextComm m j)).symm).hom) :=
  letI : Algebra (actionRankRing (m ⊔ j)) K := (actionRankIn (m ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing m) (actionRankRing (m ⊔ j)) :=
    (actionRankTransition (show m ≤ m ⊔ j from le_sup_left)).toAlgebra
  let l := Classical.choose (descendSectionEnd (descendNext m j) π s V lift hsec)
  have hl := Classical.choose_spec (descendSectionEnd (descendNext m j) π s V lift hsec)
  have hb := descendSectionCoverEnd (I := I) (descendNext m j) Y Z s _ _ hs
    (descendSectionBaseComp f h (show m ≤ m ⊔ j from le_sup_left))


  haveI : IsSeparated ((Over.pullback (descendNext m j)).obj X).hom := show IsSeparated (pullback.snd X.hom (descendNext m j)) from inferInstance
  haveI : Flat ((Over.pullback (descendNext m j)).obj X).hom := show Flat (pullback.snd X.hom (descendNext m j)) from inferInstance
  haveI : LocallyOfFiniteType ((Over.pullback (descendNext m j)).obj X).hom := show LocallyOfFiniteType (pullback.snd X.hom (descendNext m j)) from inferInstance
  haveI : IsProper ((Over.pullback (descendNext m j)).obj Y).hom := show IsProper (pullback.snd Y.hom (descendNext m j)) from inferInstance
  haveI : Smooth ((Over.pullback (descendNext m j)).obj Y).hom := show Smooth (pullback.snd Y.hom (descendNext m j)) from inferInstance
  haveI : GeometricallyConnected ((Over.pullback (descendNext m j)).obj Y).hom := show GeometricallyConnected (pullback.snd Y.hom (descendNext m j)) from inferInstance
  have hp0 := fun r => descendKernelProj (descendNextComm m j) π arrow e d hp r
  letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
  
  haveI := he j
  haveI := hd j
  @descendStageIntro K I J _ _ _ _ G B _ _ _ _ arrow c R _ Z n V (m ⊔ j) ((actionRankTransition (h.trans (show m ≤ m ⊔ j from le_sup_left))).comp f) ((Over.pullback (descendNext m j)).obj X) ((Over.pullback (descendNext m j)).obj Y) _ _ _ _ _ _ _ _
      ((Over.pullback (descendNext m j)).map π ≫ (descendProducts (descendNext m j) I Y).inv)
      ((descendProducts (descendNext m j) I Y).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y).hom (descendNext m j) ≫ s) hb l hl
      ((torusBaseChangeIso (actionRankRing m) (actionRankRing (m ⊔ j)) J).hom ≫ (Over.pullback (descendNext m j)).map incl)
      (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm m j)).symm) (he j)
      (d ≪≫ (goodOpenIso Y _ _ _ (descendNextComm m j)).symm) (hd j)

      hp0

set_option maxHeartbeats 65000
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
    (e : G ≅ (Over.pullback (descendTailBase m)).obj X) [IsMonHom e.hom]
    (d : B ≅ (Over.pullback (descendTailBase m)).obj Y) [IsMonHom d.hom]
    (hp : ∀ a, (arrow ≫ Pi.π (fun _ : I => B) a) ≫ d.hom =
      e.hom ≫ (Over.pullback (descendTailBase m)).map (π ≫ Pi.π (fun _ : I => Y) a))
    (ht : letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
          c ≫ e.hom = torusLift (actionRankRing m) K J ≫ (Over.pullback (descendTailBase m)).map incl)
    (ker : letI := actionRankPi I Y
           let F := Over.pullback (descendTailBase m)
           IsPullback (F.map incl) (F.map (lineBase _)) (F.map π)
             (F.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)))) :
    ∃ (r : actionRankIndex K) (hr : i ≤ r),
      letI : Algebra (actionRankRing r) K := (actionRankIn r).toAlgebra
      ActionRankLocalStage G B arrow c Z V ((actionRankTransition hr).comp f) := by
  haveI : IsProper (∏ᶜ fun _ : I => Y).hom := actionRankProperPower Y I
  obtain ⟨j,hj⟩ := (descendKernelEnd m π incl ker).exists
  refine ⟨m ⊔ j, h.trans le_sup_left, ?_⟩
  have t := descendStageTerm f h arrow c π Z V s hs lift hsec incl e d hp ht j (fun a => by
    haveI := descendKernelMon (descendNextComm m a) X
    rw [Iso.trans_hom, Iso.symm_hom]
    infer_instance) (fun a => by
    haveI := descendKernelMon (descendNextComm m a) Y
    rw [Iso.trans_hom, Iso.symm_hom]
    infer_instance)
  have htor : ∀ j : actionRankIndex K,
      letI : Algebra (actionRankRing m) (actionRankRing (m ⊔ j)) :=
        (actionRankTransition (show m ≤ m ⊔ j from le_sup_left)).toAlgebra
      letI : Algebra (actionRankRing (m ⊔ j)) K := (actionRankIn (m ⊔ j)).toAlgebra
      c ≫ (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm m j)).symm).hom =
        torusLift (actionRankRing (m ⊔ j)) K J ≫ (Over.pullback (descendTailBase (m ⊔ j))).map
          ((torusBaseChangeIso (actionRankRing m) (actionRankRing (m ⊔ j)) J).hom ≫
            (Over.pullback (descendNext m j)).map incl) := by
    intro a
    letI : Algebra (actionRankRing m) (actionRankRing (m ⊔ a)) :=
      (actionRankTransition (show m ≤ m ⊔ a from le_sup_left)).toAlgebra
    letI : Algebra (actionRankRing (m ⊔ a)) K := (actionRankIn (m ⊔ a)).toAlgebra
    letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
    exact descendStageRingTorus (R := actionRankRing m) (S := actionRankRing (m ⊔ a)) (K := K) (J := J)
      (actionRankIn_transition_apply (show m ≤ m ⊔ a from le_sup_left)) (descendNextComm m a)
      rfl rfl rfl (torusBaseChangeIso (actionRankRing m) (actionRankRing (m ⊔ a)) J).hom
      (torusLift (actionRankRing (m ⊔ a)) K J) (torusLift (actionRankRing m) K J)
      HEq.rfl HEq.rfl HEq.rfl e c incl ht
  have ht0 := htor j
  letI : Algebra (actionRankRing m) (actionRankRing (m ⊔ j)) :=
    (actionRankTransition (show m ≤ m ⊔ j from le_sup_left)).toAlgebra
  letI : Algebra (actionRankRing (m ⊔ j)) K := (actionRankIn (m ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
  refine t ?_ (show IsSeparated (pullback.snd X.hom (descendNext m j)) from inferInstance) (show Flat (pullback.snd X.hom (descendNext m j)) from inferInstance) hj
  exact ht0

#print axioms descendStageFinish
end Q484.HeightFull
