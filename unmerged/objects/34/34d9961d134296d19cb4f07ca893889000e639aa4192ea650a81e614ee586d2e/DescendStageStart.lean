import Q484.HeightFull.DescendCoveredSpread
import Q484.HeightFull.DescendActualModel
import Q484.HeightFull.DescendPatchSection
import Q484.HeightFull.DescendPrepareProjection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Height.IntegralTorus Filter Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem descendStageStart {K : Type} [Field K] [NumberField K]
    (extend : ActionRankMilneExtension K)
    (stage : ∀ (I J : Type) [Finite I] [Finite J] (C : AbelianVariety K)
      (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
      [GrpObj (∏ᶜ fun _ : I => C.variety)] [∀ i, IsMonHom (Pi.π (fun _ : I => C.variety) i)]
      (arrow : G ⟶ (∏ᶜ fun _ : I => C.variety)) [IsMonHom arrow]
      (c : schemeTorus K J ⟶ G) (_ : IsPullback c (lineBase _) arrow 1)
      (R : Type) [CommRing R] [Algebra R K]
      (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
      [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
      (d : C.variety ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom],
      let Z := ∏ᶜ fun _ : I => Y
      ∀ {n : ℕ} (V : Fin n → Z.left.Opens)
        (i : actionRankIndex K) (f : R →+* actionRankRing i)
        (_ : (actionRankIn i).comp f = algebraMap R K),
        let β := Spec.map (CommRingCat.ofHom f)
        ∀ (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom]
          [LocallyOfFiniteType X.hom] [Flat X.hom] [IsSeparated X.hom]
          (π : X ⟶ Over.mk (pullback.fst β Z.hom))
          [QuasiCompact π.left] [LocallyOfFiniteType π.left] [Flat π.left] [IsSeparated π.left]
          (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
          (_ : e.hom.left ≫ pullback.fst X.hom (descendTailBase i) ≫ π.left ≫ pullback.snd β Z.hom =
            arrow.left ≫ (actionRankPowerIso I d).hom.left ≫ pullback.fst Z.hom (goodOpenSpec R K))
          (lift : ∀ j, (pullback.snd β Z.hom ⁻¹ᵁ V j).toScheme ⟶ X.left)
          (_ : ∀ j, lift j ≫ π.left = (pullback.snd β Z.hom ⁻¹ᵁ V j).ι),
        ∃ (m : actionRankIndex K) (h : i ≤ m),
          letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
          ActionRankLocalStage G C.variety arrow c Z V ((actionRankTransition h).comp f)) :
    ActionRankSpread K := by
  apply descendCoveredSpread extend
  intro I J fi fj C G gx cx gp hp arrow hm c ker n U cover sections a ha R ring alg loc ext hu
  intro Y gy cy proper smooth conn d hd Z V hV i f hf tail
  obtain ⟨noeth,_,_⟩ := actionRankBaseRing a ha R hu
  choose sec hsec using sections
  obtain ⟨m,h,_,X,proj,b,iso,hc,ht,hflat,hsep,_,bs,hi,charts⟩ :=
    descendActualModel (I := I) i f hf ker Y (actionRankPowerIso I d) U V hV sec hsec cover tail i
  let β := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
  let u := pullback.fst β Z.hom
  let s := pullback.snd β Z.hom
  have sur := tail m h (Over.mk u) s (pullback.condition.symm)
  obtain ⟨qc,ft,flat,sep⟩ := descendPrepareProjection J (s ≫ Z.hom) proj
    (fun j => s ⁻¹ᵁ V j) sur charts
  obtain ⟨lift,hl⟩ := descendPatchSection J s Z.hom proj V charts
  have hf' : (actionRankIn m).comp ((actionRankTransition h).comp f) = algebraMap R K := by
    apply RingHom.ext
    intro x
    exact (actionRankIn_transition_apply h (f x)).trans (DFunLike.congr_fun hf x)
  have he : iso.hom.left ≫ pullback.fst (proj ≫ u) (descendTailBase m) ≫ proj ≫ s =
      arrow.left ≫ (actionRankPowerIso I d).hom.left ≫ pullback.fst Z.hom (goodOpenSpec R K) := by
    calc
      _ = (iso.hom.left ≫ pullback.fst (proj ≫ u) (descendTailBase m) ≫ proj) ≫ s := by
        simp only [Category.assoc]
      _ = _ := by rw [hi,Category.assoc,bs]
  obtain ⟨l,k,done⟩ := @stage I J fi fj C G gx cx gp hp arrow hm c ker R ring ext Y gy cy proper smooth conn d hd n V m ((actionRankTransition h).comp f)
    hf' (Over.mk (proj ≫ u)) hc ht hflat hsep (Over.homMk proj rfl) qc ft flat sep iso he lift hl
  refine ⟨l,h.trans k,?_⟩
  rw [← actionRankTransition_comp h k]
  exact done

#print axioms descendStageStart
end Q484.HeightFull

