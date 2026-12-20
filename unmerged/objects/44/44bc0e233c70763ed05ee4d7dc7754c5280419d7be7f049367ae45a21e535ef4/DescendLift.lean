import Q484.HeightFull.DescendDense
import Q484.HeightFull.DescendReduced
import Q484.Geometry.ClosedDense
import Q484.HeightFull.ActionSubSplit
import Q484.Rank.ClosedGroupObject

namespace Q484.HeightFull
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

open AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
private theorem closedLiftRange {S : Scheme.{0}} {X Y Z : Over S}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [AlgebraicGeometry.IsReduced Y.left]
    (h : Set.range g.left ⊆ Set.range i.left) :
    ∃ j : Y ⟶ X, j ≫ i = g := by
  have hk : i.left.ker ≤ g.left.ker := by
    rw [← map_bot g.left, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    exact i.left.range_subset_ker_support (h ⟨y, rfl⟩)
  let j := IsClosedImmersion.lift i.left g.left hk
  have hj : j ≫ i.left = g.left := IsClosedImmersion.lift_fac _ _ _
  have hw : j ≫ X.hom = Y.hom := by
    rw [← Over.w i, ← Category.assoc, hj, Over.w g]
  exact ⟨Over.homMk j hw, Over.OverMorphism.ext hj⟩

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [CharZero K] [IsAlgClosed K]

theorem descendLift (K : Type) [Field K] [Algebra L K] [CharZero K] [IsAlgClosed K]
    {X Y Z : Over (Spec (.of L))}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [AlgebraicGeometry.IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (h : ∀ y : Over.mk (fieldSpecMap L K) ⟶ Y,
      ∃ x : Over.mk (fieldSpecMap L K) ⟶ X, x ≫ i = y ≫ g) :
    ∃ j : Y ⟶ X, j ≫ i = g := by
  apply closedLiftRange i g
  rintro _ ⟨y, rfl⟩
  have hc := (Scheme.Hom.isClosedEmbedding i.left).isClosed_range.preimage g.left.continuous
  refine (closure_minimal ?_ hc) (descendDense K Y y)
  rintro _ ⟨p, rfl⟩
  obtain ⟨q,hq⟩ := h p
  exact ⟨q.left (⊥ : PrimeSpectrum K), congrArg
    (fun t : Over.mk (fieldSpecMap L K) ⟶ Z => t.left (⊥ : PrimeSpectrum K)) hq⟩


open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000

theorem descendSubgroup (B : AbelianVariety L) (X : Over (Spec (.of L)))
    (i : X ⟶ B.variety) (hi : IsClosedImmersion i.left) (hr : AlgebraicGeometry.IsReduced X.left)

    (hz : (0 : B.pointsOver K) ∈ actionSubImage K i)
    (hd : ∀ x ∈ actionSubImage K i, ∀ y ∈ actionSubImage K i, x - y ∈ actionSubImage K i) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i := by
  have hp : IsProper X.hom := by rw [← Over.w i]; infer_instance
  have hred := descendReduced X
  have hmono : Mono i := by
    constructor
    intro Y a b he
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun g : Y ⟶ B.variety => g.left) he
  have hfinite : LocallyOfFiniteType (X ⊗ X).hom := by
    change LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have mem (x : Over.mk (fieldSpecMap L K) ⟶ X) :
      Additive.ofMul (x ≫ i) ∈ actionSubImage K i := ⟨x,rfl⟩
  have neg (x : B.pointsOver K) (hx : x ∈ actionSubImage K i) :
      -x ∈ actionSubImage K i := by simpa only [zero_sub] using hd 0 hz x hx
  have add (x y : B.pointsOver K) (hx : x ∈ actionSubImage K i)
      (hy : y ∈ actionSubImage K i) : x + y ∈ actionSubImage K i := by
    simpa only [sub_neg_eq_add] using hd x hx (-y) (neg y hy)
  have hu : AlgebraicGeometry.IsReduced (fieldSource L).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of L))
    exact (affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced L))
  have hf : LocallyOfFiniteType (fieldSource L).hom := by
    change LocallyOfFiniteType (𝟙 (Spec (.of L)))
    infer_instance
  obtain ⟨one,hone⟩ := descendLift K i (1 : fieldSource L ⟶ B.variety) (by
    intro y
    rw [MonObj.comp_one]
    exact hz)
  obtain ⟨mul,hmul⟩ := descendLift K i ((fst X X ≫ i) * (snd X X ≫ i)) (by
    intro y
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    exact add _ _ (mem (y ≫ fst X X)) (mem (y ≫ snd X X)))
  obtain ⟨inv,hinv⟩ := descendLift K i i⁻¹ (by
    intro y
    rw [GrpObj.comp_inv]
    exact neg _ (mem y))
  exact Q484.Rank.closedGroupObject i one mul inv hone hmul hinv

#print axioms descendSubgroup
end Q484.HeightFull



