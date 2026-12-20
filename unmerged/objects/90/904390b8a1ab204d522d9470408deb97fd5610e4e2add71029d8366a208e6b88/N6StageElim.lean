import Q484.HeightFull.DescendStageStart
import Q484.HeightFull.DescendStageRingMiddle
import Q484.HeightFull.DescendStageFinish
import Q484.HeightFull.DescendSectionGeometry
import Q484.HeightFull.DescendGroupTail
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000
set_option maxRecDepth 5500
set_option pp.proofs false

theorem n6StageElim {K : Type} [Field K] [NumberField K]
    (extend : ActionRankMilneExtension K) : ActionRankSpread K := by
  apply descendStageStart extend
  intro I J fi fj C G gx cx gp hp arrow hm c ker R ring ext Y gy cy proper smooth conn d hd
  intro Z n V i f hf β X hc ht hflat hsep π qc ft flat sep e he lift hl
  have h : descendTailBase i ≫ β = goodOpenSpec R K := by
    change Spec.map (CommRingCat.ofHom (actionRankIn i)) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (algebraMap R K))
    rw [← Spec.map_comp, ← hf]
    rfl
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  refine Exists.elim (descendGroupTail i X e c).exists ?_
  intro j pair
  refine Exists.elim pair.1 ?_
  intro gx' rest
  refine Exists.elim rest ?_
  intro cx' he'
  have sq := pair.2
  as_aux_lemma =>
    let u := descendNext i j
    let F := Over.pullback u
    let Y₀ := (Over.pullback β).obj Y
    let p := π ≫ (descendPowerStage β I Y).inv
    let q := F.map p ≫ (descendProducts u I Y₀).inv
    let s := (descendPowerStage β I Y).hom.left ≫ pullback.snd β Z.hom
    have hs : s ≫ Z.hom = (∏ᶜ fun _ : I => Y₀).hom ≫ β := by
      unfold s
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      exact congrArg (fun t => t ≫ β) (Over.w (descendPowerStage β I Y).hom)
    as_aux_lemma =>
      obtain ⟨l,hl'⟩ := descendSectionInitial (I := I) (Y := Y) β π V lift hl
      obtain ⟨l',hl''⟩ := descendSectionEnd (I := I) (Y := Y₀) u p s V l hl'
      have hβ : u ≫ β = Spec.map (CommRingCat.ofHom ((actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).comp f)) := by
        change Spec.map (CommRingCat.ofHom (actionRankTransition (show i ≤ i ⊔ j from le_sup_left))) ≫ Spec.map (CommRingCat.ofHom f) = _
        rw [← Spec.map_comp]
        rfl
      have hb := descendSectionCoverEnd (I := I) u Y₀ Z s _ _ hs hβ
    
      obtain ⟨qc',ft',flat',sep'⟩ := descendSectionGeometry (I := I) (Y := Y) β π u
      have hd' := descendStageMiddleMon h (descendNextComm i j) d
      have hp' := descendSectionProjection h arrow π e d he u _ (descendNextComm i j)
      obtain ⟨incl,htor,hker⟩ := descendStageRingMiddle i j h arrow π e d he c ker sq
      as_aux_lemma =>
        haveI : IsProper Y₀.hom := show IsProper (pullback.snd Y.hom β) from inferInstance
        haveI : Smooth Y₀.hom := show Smooth (pullback.snd Y.hom β) from inferInstance
        haveI : GeometricallyConnected Y₀.hom := show GeometricallyConnected (pullback.snd Y.hom β) from inferInstance
        haveI : IsProper (F.obj Y₀).hom := show IsProper (pullback.snd Y₀.hom u) from inferInstance
        haveI : Smooth (F.obj Y₀).hom := show Smooth (pullback.snd Y₀.hom u) from inferInstance
        haveI : GeometricallyConnected (F.obj Y₀).hom := show GeometricallyConnected (pullback.snd Y₀.hom u) from inferInstance
        haveI : Flat (F.obj X).hom := show Flat (pullback.snd X.hom u) from inferInstance
        haveI : IsSeparated (F.obj X).hom := show IsSeparated (pullback.snd X.hom u) from inferInstance
        haveI : LocallyOfFiniteType (F.obj X).hom := show LocallyOfFiniteType (pullback.snd X.hom u) from inferInstance
        as_aux_lemma =>
          exact @descendStageFinish K I J R _ _ fi fj ring i (i ⊔ j) f le_sup_left
            (F.obj X) (F.obj Y₀) gx' cx' _ _ _ _ _ _ _ _ G C.variety gx cx _ _ arrow c
            q geom.2.2.1 geom.2.2.2 geom.1 geom.2.1 Z n V
            ((descendProducts u I Y₀).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y₀).hom u ≫ s)
            hb l' hl'' incl (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm) he'
            ((d ≪≫ (goodOpenIso Y β _ _ h).symm) ≪≫
              (goodOpenIso Y₀ _ _ _ (descendNextComm i j)).symm) hd' hp' joint.1 joint.2
      
    
  


#print axioms n6StageElim
end Q484.HeightFull







