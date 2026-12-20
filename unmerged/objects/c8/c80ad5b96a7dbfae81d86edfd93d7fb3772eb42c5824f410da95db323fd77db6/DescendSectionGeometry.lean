import Q484.HeightFull.DescendPowerStage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem descendSectionGeometryMap {T U : Scheme.{0}} {X D : Over T}
    (u : U ⟶ T) (π : X ⟶ D) :
    IsPullback (pullback.fst X.hom u) ((Over.pullback u).map π).left π.left
      (pullback.fst D.hom u) := by
  apply IsPullback.flip
  have h : ((Over.pullback u).map π).left ≫ pullback.fst D.hom u =
      pullback.fst X.hom u ≫ π.left := pullback.lift_fst _ _ _
  apply IsPullback.of_right _ h (IsPullback.of_hasPullback D.hom u).flip
  rw [show ((Over.pullback u).map π).left ≫ pullback.snd D.hom u =
      pullback.snd X.hom u from pullback.lift_snd _ _ _, Over.w π]
  exact (IsPullback.of_hasPullback X.hom u).flip

theorem descendSectionGeometry {S T U : Scheme.{0}} {I : Type} [Finite I] {X : Over T} {Y : Over S}
    (β : T ⟶ S) (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    [QuasiCompact π.left] [LocallyOfFiniteType π.left] [Flat π.left] [IsSeparated π.left]
    (u : U ⟶ T) :
    let q := (Over.pullback u).map (π ≫ (descendPowerStage β I Y).inv) ≫
      (descendProducts u I ((Over.pullback β).obj Y)).inv
    QuasiCompact q.left ∧ LocallyOfFiniteType q.left ∧ Flat q.left ∧ IsSeparated q.left := by
  intro q
  let p := π ≫ (descendPowerStage β I Y).inv
  have h := descendSectionGeometryMap u p
  have hq : QuasiCompact p.left := by unfold p; rw [Over.comp_left]; infer_instance
  have ht : LocallyOfFiniteType p.left := by unfold p; rw [Over.comp_left]; infer_instance
  have hf : Flat p.left := by unfold p; rw [Over.comp_left]; infer_instance
  have hs : IsSeparated p.left := by unfold p; rw [Over.comp_left]; infer_instance
  have hc := MorphismProperty.of_isPullback (P := @QuasiCompact) h hq
  have hl := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h ht
  have ha := MorphismProperty.of_isPullback (P := @Flat) h hf
  have he := MorphismProperty.of_isPullback (P := @IsSeparated) h hs
  unfold q
  rw [Over.comp_left]
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

#print axioms descendSectionGeometry
end Q484.HeightFull
