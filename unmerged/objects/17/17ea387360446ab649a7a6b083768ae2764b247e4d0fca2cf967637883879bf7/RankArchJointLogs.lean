import Q484.HeightComplex.RankArchJointVector
import Q484.HeightFull.VectorOriginLift
import Q484.HeightFull.MarkedArchClassical
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Signed
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem rankArchJointLogs {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {A : AbelianVariety L} {E : VectorExtension A}
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total}
    {c g₂ : L} (data : MarkedArchClassical E e s c g₂)
    (a : A.points) (R : E.points) (z : ℂ) (ha : a ≠ 0)
    (hval : ∃ hy : (markedSelfEquiv A.variety a).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        markedSelfEquiv E.total R = sectionValueAt E e s 2 (markedSelfEquiv A.variety a) hy ∧
        vectorAt E (markedSelfEquiv E.total R)
          (sectionValueAt E e s 2 (markedSelfEquiv A.variety a) hy) = 0)
    (hz : data.projC z = restrictPoints A.variety (fieldPointArrow L ℂ) a) :
    restrictPoints E.total (fieldPointArrow L ℂ) R = data.expV (z,data.ζ z) := by
  obtain ⟨hy,he,_⟩ := hval
  have hn : data.projC z ≠ 0 := by
    rw [hz]
    exact (map_ne_zero_iff _ (fieldPoints_injective L ℂ A.variety)).mpr ha
  have hc := data.ch z 0 hn
  rw [zero_add,map_zero,add_zero,vectorLocalAtZero_ne _ _ _ _ hn] at hc
  let b := markedSelfEquiv A.variety a
  let v : Over.mk (fieldSpecMap L L) ⟶ standardObject A e 2 :=
    chartPull (ambientEval (e ⁻¹ᵁ U L 2) b.toMul hy)
  let f := fieldPointArrow L ℂ ≫ markedSelfInverse L
  have hv : v ≫ standardMap A e 2 = b.toMul := chartPoint_eq A e 2 b hy
  have hp : (f ≫ v) ≫ standardMap A e 2 = (data.projC z).toMul := by
    rw [Category.assoc,hv,hz]
    unfold f
    rw [Category.assoc]
    exact congrArg (fun t : A.points => fieldPointArrow L ℂ ≫ t.toMul)
      ((markedSelfEquiv A.variety).symm_apply_apply a)
  obtain ⟨hm,hs⟩ := vectorOriginLiftAt E e s 2 (f ≫ v) (data.projC z) hp
  rw [hc,vectorLocalValue,dif_pos hm,← hs]
  apply Additive.toMul.injective
  change fieldPointArrow L ℂ ≫ R.toMul = (f ≫ v) ≫ s 2
  unfold f
  rw [Category.assoc,Category.assoc]
  exact congrArg (fun t : E.points => fieldPointArrow L ℂ ≫ t.toMul)
    ((markedSelfEquiv E.total).eq_symm_apply.mpr he)

#print axioms rankArchJointLogs
end Q484.Height
