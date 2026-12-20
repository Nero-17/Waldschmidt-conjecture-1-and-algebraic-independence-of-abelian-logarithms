import Q484.HeightFull.VectorCubicLift
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] {X : Over (Spec (.of K))}

theorem actionCubicIso (a b : K) [AlgebraicGeometry.IsReduced X.left]
    (i : X.left ⟶ space (Fin 3) K) [IsClosedImmersion i]
    (hi : i ≫ projection (Fin 3) K = X.hom) (hr : Set.range i = ↑(vectorCubicSet a b)) :
    ∃ e : X ≅ vectorCubic a b, e.hom.left ≫ vectorCubicEmbedding a b = i := by
  obtain ⟨j,hj,hrj,r⟩ := vectorCubicClosed a b
  obtain ⟨f,hf,_⟩ := vectorCubicLift a b i (fun x => by
    change i x ∈ (↑(vectorCubicSet a b) : Set _)
    rw [← hr]
    exact ⟨x,rfl⟩)
  have hk : i.ker ≤ (vectorCubicEmbedding a b).ker := by
    rw [← map_bot (vectorCubicEmbedding a b), le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    apply i.range_subset_ker_support
    rw [hr, ← hrj]
    exact ⟨y,rfl⟩
  let g := IsClosedImmersion.lift i (vectorCubicEmbedding a b) hk
  have hg : g ≫ i = vectorCubicEmbedding a b := IsClosedImmersion.lift_fac _ _ _
  have fw : f ≫ (vectorCubic a b).hom = X.hom := by
    rw [← hj,← Category.assoc,hf,hi]
  have gw : g ≫ X.hom = (vectorCubic a b).hom := by
    rw [← hi,← Category.assoc,hg,hj]
  refine ⟨⟨Over.homMk f fw,Over.homMk g gw,?_,?_⟩,hf⟩
  · apply Over.OverMorphism.ext
    change f ≫ g = 𝟙 X.left
    apply (cancel_mono i).mp
    rw [Category.assoc,hg,hf,Category.id_comp]
  · apply Over.OverMorphism.ext
    change g ≫ f = 𝟙 (vectorCubic a b).left
    apply (cancel_mono (vectorCubicEmbedding a b)).mp
    rw [Category.assoc,hf,hg,Category.id_comp]

#print axioms actionCubicIso
end Q484.HeightFull
