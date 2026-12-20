import Q484.Quant.DivisionSequence
import Q484.OneEquation.OrientedCost
import Q484.Division.ReceivingRows
import Q484.MixedSlots.ThreeShiftColumn
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2500000
variable {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosed L]
  [CharZero L] [DecidableEq L] {A : AbelianVariety K} (E : VectorExtension A)
  {W : I × Fin 4 → WeierstrassCurve.Affine K}
  (incl : ∀ a, Point ((W a).baseChange L) →+ fieldRows A.variety L)
  (inj : ∀ a, Function.Injective (incl a))
  (eqv : ∀ a (gal : L ≃ₐ[K] L) x, incl a (gal • x) = gal • incl a x)

include inj eqv in
theorem sourceTowerFixed (F : IntermediateField K L) [Normal K F] {N : ℕ} (hn : 0 < N)
    (ht : ∀ y, N • y = 0 → ∃ x, towerPoints K F L E.total x = y)
    (gal : L ≃ₐ[K] L) (hgal : gal.restrictNormal F = 1) (a : I × Fin 4)
    (x : killedBy N (Point ((W a).baseChange L))) : gal • x.val = x.val := by
  have hx : N • incl a x.val = 0 := by
    rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]
  obtain ⟨y,hy,hp⟩ := vector_torsion_lift L E hn.ne' (incl a x.val) hx
  obtain ⟨z,hz⟩ := ht y hy
  have he : towerPoints K F L A.variety (E.project (Over.mk (fieldSpecMap K F)) z) = incl a x.val := by
    rw [← hp, ← hz]
    exact congrArg Additive.ofMul (Category.assoc (towerArrow K F L) z.toMul E.projection).symm
  apply inj a
  rw [eqv, ← he, ← towerPoints_commutes, hgal, one_smul]

end Q484.Crystal.NeroFirstCopy

