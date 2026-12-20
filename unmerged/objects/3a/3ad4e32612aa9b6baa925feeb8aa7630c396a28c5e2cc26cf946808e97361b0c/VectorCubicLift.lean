import Q484.HeightFull.VectorCubicClosed
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] {X : Scheme.{0}}

theorem vectorCubicLift [AlgebraicGeometry.IsReduced X] (a b : K)
    (f : X ⟶ space (Fin 3) K) (h : ∀ x, f x ∈ vectorCubicSet a b) :
    ∃! g : X ⟶ (vectorCubic a b).left, g ≫ vectorCubicEmbedding a b = f := by
  let i := vectorCubicEmbedding a b
  haveI : IsClosedImmersion i := (vectorCubicClosed a b).1
  have hk : i.ker ≤ f.ker := by
    rw [← map_bot f, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    apply i.range_subset_ker_support
    change f y ∈ Set.range (vectorCubicEmbedding a b)
    rw [(vectorCubicClosed a b).2.2.1]
    exact h y
  refine ⟨IsClosedImmersion.lift i f hk,IsClosedImmersion.lift_fac _ _ _,?_⟩
  intro g hg
  apply (cancel_mono i).mp
  exact hg.trans (IsClosedImmersion.lift_fac _ _ _).symm

theorem vectorCubicPoint (a b : K) {F : Type} [Field F] [Algebra K F]
    (f : Spec (.of F) ⟶ space (Fin 3) K)
    (hf : f ≫ projection (Fin 3) K = fieldSpecMap K F)
    (h : f (⊥ : PrimeSpectrum F) ∈ vectorCubicSet a b) :
    ∃! g : Over.mk (fieldSpecMap K F) ⟶ vectorCubic a b, g.left ≫ vectorCubicEmbedding a b = f := by
  obtain ⟨g,hg,uniq⟩ := vectorCubicLift a b f (fun x => by
    rw [Subsingleton.elim x (⊥ : PrimeSpectrum F)]
    exact h)
  have hw : g ≫ (vectorCubic a b).hom = fieldSpecMap K F := by
    rw [← (vectorCubicClosed a b).2.1, ← Category.assoc,hg,hf]
  exact ⟨Over.homMk g hw,hg,fun u hu => Over.OverMorphism.ext (uniq u.left hu)⟩
#print axioms vectorCubicPoint
end Q484.HeightFull
