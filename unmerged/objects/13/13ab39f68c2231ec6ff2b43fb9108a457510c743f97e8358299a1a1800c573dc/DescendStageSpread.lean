import Q484.HeightFull.DescendStagePacked
import Q484.HeightFull.DescendStageStart
import Q484.HeightFull.DescendStageRingMiddle
import Q484.HeightFull.DescendStageFinish
import Q484.HeightFull.DescendSectionGeometry
import Q484.HeightFull.DescendGroupTail
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.JointCrystal Q484.Geometry
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 55000
set_option maxRecDepth 5500
set_option pp.proofs false

theorem descendStageSpec {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (b : R →+* T) (h : g.comp f = b) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom b) := by
  subst b
  rw [← Spec.map_comp]
  rfl

theorem descendStageGeometry {K : Type} [Field K] [NumberField K] :
    ∀ (I J : Type) [Finite I] [Finite J] (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
      (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
      [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
      (arrow : G ⟶ (∏ᶜ fun _ : I => B)) [IsMonHom arrow]
      (c : schemeTorus K J ⟶ G) (_ : IsPullback c (lineBase _) arrow 1)
      (R : Type) [CommRing R] [Algebra R K]
      (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
      [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
      (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom],
      letI Z := ∏ᶜ fun _ : I => Y
      ∀ {n : ℕ} (V : Fin n → Z.left.Opens)
        (i : actionRankIndex K) (f : R →+* actionRankRing i)
        (_ : (actionRankIn i).comp f = algebraMap R K),
        letI β := Spec.map (CommRingCat.ofHom f)
        ∀ (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom]
          [LocallyOfFiniteType X.hom] [Flat X.hom] [IsSeparated X.hom]
          (π : X ⟶ Over.mk (pullback.fst β Z.hom))
          [QuasiCompact π.left] [LocallyOfFiniteType π.left] [Flat π.left] [IsSeparated π.left]
          (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
          (_ : e.hom.left ≫ pullback.fst X.hom (descendTailBase i) ≫ π.left ≫ pullback.snd β Z.hom =
            arrow.left ≫ (actionRankPowerIso I d).hom.left ≫ pullback.fst Z.hom (goodOpenSpec R K))
          (lift : ∀ j, (pullback.snd β Z.hom ⁻¹ᵁ V j).toScheme ⟶ X.left)
          (_ : ∀ j, lift j ≫ π.left = (pullback.snd β Z.hom ⁻¹ᵁ V j).ι),
        ∀ (j : actionRankIndex K),
          letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
          letI T := (Over.pullback (descendNext i j)).obj X
          ∀ [GrpObj T] [IsCommMonObj T],
          IsMonHom (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom →
          descendOverAt i (X := schemeTorus (actionRankRing i) J) (Y := X)
            ((torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ e.hom) j →
        ∃ (m : actionRankIndex K) (h : i ≤ m),
          letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
          ActionRankLocalStage G B arrow c Z V ((actionRankTransition h).comp f) := by
  intro I J fi fj B gb cb G gx cx gp hp arrow hm c ker R ring ext Y gy cy proper smooth conn d hd
  intro n V i f hf X hc ht hflat hsep π qc ft flat sep e he lift hl
  letI Z := ∏ᶜ fun _ : I => Y
  letI β := Spec.map (CommRingCat.ofHom f)
  have h : descendTailBase i ≫ β = goodOpenSpec R K :=
    descendStageSpec f (actionRankIn i) (algebraMap R K) hf
  intro j gx' cx' he' sq
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI u := descendNext i j
  letI F := Over.pullback u
  letI Y₀ := (Over.pullback β).obj Y
  letI p := π ≫ (descendPowerStage β I Y).inv
  letI q := F.map p ≫ (descendProducts u I Y₀).inv
  letI s := (descendPowerStage β I Y).hom.left ≫ pullback.snd β Z.hom
  have hs : s ≫ Z.hom = (∏ᶜ fun _ : I => Y₀).hom ≫ β := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (fun t => t ≫ β) (Over.w (descendPowerStage β I Y).hom)
  obtain ⟨l,hl'⟩ := descendSectionInitial (I := I) (Y := Y) β π V lift hl
  obtain ⟨l',hl''⟩ := descendSectionEnd (I := I) (Y := Y₀) u p s V l hl'
  have hβ := descendStageSpec f (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)) _ rfl
  have hb := descendSectionCoverEnd (I := I) u Y₀ Z s _ _ hs hβ

  obtain ⟨qc',ft',flat',sep'⟩ := descendSectionGeometry (I := I) (Y := Y) β π u
  have hd' := descendStageMiddleMon h (descendNextComm i j) d
  have hp' := descendSectionProjection h arrow π e d he u _ (descendNextComm i j)
  have pack := descendStageRingMiddle i j h arrow π e d he c ker sq
  haveI : IsProper Y₀.hom := show IsProper (pullback.snd Y.hom β) from inferInstance
  haveI : Smooth Y₀.hom := show Smooth (pullback.snd Y.hom β) from inferInstance
  haveI : GeometricallyConnected Y₀.hom := show GeometricallyConnected (pullback.snd Y.hom β) from inferInstance
  exact @descendStagePacked K I J R _ _ fi fj ring i (i ⊔ j) f le_sup_left _ u X Y₀ hflat hsep ht _ _ _ _ _ gx' cx' G B gx cx _ _ arrow c Z n V q flat' sep' qc' ft'
    ((descendProducts u I Y₀).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y₀).hom u ≫ s)
    hb l' hl'' (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm) he'
    ((d ≪≫ (goodOpenIso Y β _ _ h).symm) ≪≫
      (goodOpenIso Y₀ _ _ _ (descendNextComm i j)).symm) hd' hp' pack





theorem descendStageSpread {K : Type} [Field K] [NumberField K]
    (extend : ActionRankMilneExtension K) : ActionRankSpread K := by
  apply descendStageStart extend
  intro I J fi fj C
  intro G gx cx gp hp arrow hm c ker R ring ext Y gy cy proper smooth conn d hd
  intro Z n V i f hf β X hc ht hflat hsep π qc ft flat sep e he lift hl
  obtain ⟨j,⟨gx',cx',he'⟩,sq⟩ := (descendGroupTail i X e c).exists
  exact @descendStageGeometry K _ _ I J fi fj C.variety _ _ G gx cx gp hp arrow hm c ker R ring ext Y gy cy proper smooth conn d hd n V i f hf X hc ht hflat hsep π qc ft flat sep e he lift hl j gx' cx' he' sq
#print axioms descendStageSpread
end Q484.HeightFull





