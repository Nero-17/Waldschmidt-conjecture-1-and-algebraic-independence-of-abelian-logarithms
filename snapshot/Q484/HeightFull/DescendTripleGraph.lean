import Q484.HeightFull.DescendGraphEdge
import Q484.HeightFull.ActionRankFlatProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem descendTripleGraph {R K J I : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B}
    {c : schemeTorus K J ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left)
    (Z : Over (Spec (.of R))) [Flat Z.hom]
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (m : actionRankIndex K) (β : Spec (.of (actionRankRing m)) ⟶ Spec (.of R))
    (V : I → Z.left.Opens) (i j k : I) :
    let v := (schemeTorus R J).hom
    let A := fun a b => V b ⊓ V a
    let H := A i j ⊓ A j k
    let χ := pullback.fst β (descendStageX Z.hom v H)
    let r := descendStageR β Z.hom v H
    let x := descendStageV β Z.hom v H
    ∀ d : ∀ a b, pullback β (descendStageX Z.hom v (A a b)) ⟶
        pullback β (descendStageX Z.hom v (A a b)),
      (∀ a b, d a b ≫ pullback.fst β _ = pullback.fst β _) →
      (∀ a b, descendEdgeProof c U sec Z e m β (A a b) a b (d a b)) →
      ∃ y z, descendActionGraph β Z.hom v (A i j) (d i j) χ r x y ∧
        descendActionGraph β Z.hom v (A j k) (d j k) χ r y z ∧
        descendActionGraph β Z.hom v (A i k) (d i k) χ r x z := by
  intro v A H χ r x d hd edges
  have hr : r ≫ Z.hom = χ ≫ β := by
    unfold r descendStageR χ
    rw [Category.assoc,Category.assoc]
    exact pullback.condition.symm
  have hx : x ≫ v = χ ≫ β := by
    unfold x descendStageV χ
    rw [Category.assoc,← pullback.condition]
    exact (pullback.condition (f := β) (g := descendStageX Z.hom v H)).symm
  have step (a b : I) (h : H ≤ A a b) (q : _ ⟶ (schemeTorus R J).left)
      (hq : q ≫ v = χ ≫ β) := descendActionTotal β Z.hom v (A a b) (d a b) χ r
        (hd a b) hr (pullback.snd β _ ≫ pullback.fst (H.ι ≫ Z.hom) v ≫ Z.left.homOfLE h)
        (by rw [Category.assoc,Category.assoc,Scheme.homOfLE_ι]) q hq
  obtain ⟨y,hij,hy⟩ := step i j inf_le_left x hx
  obtain ⟨z,hjk,hz⟩ := step j k inf_le_right y hy
  obtain ⟨z',hik,hz'⟩ := step i k (le_inf (inf_le_right.trans inf_le_left)
    (inf_le_left.trans inf_le_right)) x hx
  have hv : Flat v := (actionRankFlatProducts Z J).2.2
  have hu : Flat (H.ι ≫ Z.hom) := by infer_instance
  have hu' : Flat (descendStageX Z.hom v H) := by unfold descendStageX; infer_instance
  have hχ : Flat χ := by unfold χ; infer_instance
  let W := Over.mk (pullback.snd χ (descendTailBase m))
  let p := pullback.fst χ (descendTailBase m)
  have hp : IsPullback p W.hom χ (descendTailBase m) := IsPullback.of_hasPullback _ _
  have edge := fun a b => descendGraphEdge c U sec Z e m β (A a b) a b (d a b)
    (edges a b) (W := W) χ r p hp.w
  obtain ⟨b₁,h₁,e₁⟩ := edge i j x y hij
  obtain ⟨b₂,h₂,e₂⟩ := edge j k y z hjk
  obtain ⟨b₃,h₃,e₃⟩ := edge i k x z' hik
  rw [descendTripleBase e b₂ b₁ (h₂.trans h₁.symm)] at e₂
  rw [descendTripleBase e b₃ b₁ (h₃.trans h₁.symm)] at e₃
  have eq := descendStageTriangle ker U sec b₁ i j k m hp (p ≫ x) (p ≫ y) z z'
    (hz.trans hz'.symm) e₁ e₂ e₃
  exact ⟨y,z,hij,hjk,eq.symm ▸ hik⟩

#print axioms descendTripleGraph
end Q484.HeightFull
