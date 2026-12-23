import N9FWReducedSupport
import Q484.Local.EmbeddingDimension
import Mathlib.AlgebraicGeometry.PullbackCarrier

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192

private theorem n9ClosedPullbackMap {X Y S T : Scheme.{0}}
    (i : Y ⟶ X) [IsClosedImmersion i] (f : X ⟶ S) (s : T ⟶ S) :
    ∃ j : pullback (i ≫ f) s ⟶ pullback f s,
      IsClosedImmersion j ∧
      j ≫ pullback.fst f s = pullback.fst (i ≫ f) s ≫ i ∧
      j ≫ pullback.snd f s = pullback.snd (i ≫ f) s ∧
      Set.range j = (pullback.fst f s) ⁻¹' Set.range i := by
  let p := pullback.fst f s
  let a := pullback.fst i p
  let b := pullback.snd i p
  have square : IsPullback a b i p := IsPullback.of_hasPullback i p
  have outer : IsPullback a (b ≫ pullback.snd f s) (i ≫ f) s :=
    square.paste_vert (IsPullback.of_hasPullback f s)
  let j := outer.isoPullback.inv ≫ b
  haveI hb : IsClosedImmersion b := by unfold b; infer_instance
  haveI hj : IsClosedImmersion j := by unfold j; infer_instance
  refine ⟨j,hj,?_,?_,?_⟩
  · change (outer.isoPullback.inv ≫ b) ≫ p = _
    rw [Category.assoc,← square.w,← Category.assoc,outer.isoPullback_inv_fst]
  · unfold j
    rw [Category.assoc,outer.isoPullback_inv_snd]
  · have hr : Set.range j = Set.range b :=
      outer.isoPullback.inv.homeomorph.surjective.range_comp (fun z => b z)
    exact hr.trans (Scheme.Pullback.range_snd i p)

theorem n9_fw_closed_base_dimension {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    [LocallyOfFiniteType (incidencePower (Fin k) A.variety).hom]
    (baseDim : ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of K)), LocallyOfFiniteType g →
      topologicalKrullDim (pullback g s : Scheme.{0}) ≤ topologicalKrullDim Y)
    (Z : Set (incidencePower (Fin k) A.variety).left) (hz : IsClosed Z)
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :
    let X := incidencePower (Fin k) A.variety
    let I := vanishingIdeal (X := X.left) ⟨Z,hz⟩
    let g := I.subschemeι ≫ X.hom
    AlgebraicGeometry.IsReduced I.subscheme ∧ IsClosedImmersion I.subschemeι ∧
    Set.range I.subschemeι = Z ∧ LocallyOfFiniteType g ∧
    topologicalKrullDim I.subscheme = topologicalKrullDim Z ∧
    IsClosed (fwClosed A s k Z) ∧
    (∃ j : pullback g s ⟶ fwBase A s k,
      IsClosedImmersion j ∧
      j ≫ pullback.fst X.hom s = pullback.fst g s ≫ I.subschemeι ∧
      j ≫ pullback.snd X.hom s = pullback.snd g s ∧
      Set.range j = fwClosed A s k Z) ∧
    topologicalKrullDim (fwClosed A s k Z) = topologicalKrullDim (pullback g s : Scheme.{0}) ∧
    topologicalKrullDim (fwClosed A s k Z) ≤ d := by
  intro X I g
  have hr : Set.range I.subschemeι = Z := I.range_subschemeι
  have hf : LocallyOfFiniteType g := by
    unfold g X
    infer_instance
  have hdim : topologicalKrullDim I.subscheme = topologicalKrullDim Z := by
    have h := embeddingRangeDimension I.subschemeι.isClosedEmbedding.toIsEmbedding
    rwa [hr] at h
  obtain ⟨j,hj,hfst,hsnd,rangeJ⟩ := n9ClosedPullbackMap I.subschemeι X.hom s
  have image : Set.range j = fwClosed A s k Z := by
    change Set.range j = (pullback.fst X.hom s) ⁻¹' Z
    rw [rangeJ,hr]
  have hbase : topologicalKrullDim (fwClosed A s k Z) =
      topologicalKrullDim (pullback g s : Scheme.{0}) := by
    have h := (embeddingRangeDimension j.isClosedEmbedding.toIsEmbedding).symm
    rwa [image] at h
  exact ⟨n9_reduced_closed Z hz,inferInstance,hr,hf,hdim,fwClosed_isClosed A s k Z hz,
    ⟨j,hj,hfst,hsnd,image⟩,hbase,hbase.le.trans ((baseDim I.subscheme g hf).trans
      (hdim.le.trans hd))⟩

#print axioms n9_fw_closed_base_dimension
end Q484.Local
