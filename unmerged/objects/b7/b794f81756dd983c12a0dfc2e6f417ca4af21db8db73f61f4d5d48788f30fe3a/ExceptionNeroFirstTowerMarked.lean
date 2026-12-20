import Q484.Crystal.ExceptionNeroFirstTowerBetti
import Q484.HeightFull.MarkedComplexEmbed
open scoped PeriodPair

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}
open WeierstrassCurve.Affine

theorem firstTowerMarked (data : MarkedArchClassical E e s c g₂)
    {F : Type} [Field F] [CharZero F] [Algebra L F] [DecidableEq F] [Algebra F ℂ]
    [IsScalarTower L F ℂ] (g₃ : L) (reference : CurveBetti (markedShort g₂ g₃) F)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (ker : ∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z)
    (onto : Function.Surjective proj)
    {P : Prop} (arch : 0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧ P) :
    ∃ (bet : CurveBetti (markedShort g₂ g₃) F)
      (hi : LinearIndependent ℝ ![bet.Λ (1,0),bet.Λ (0,1)]),
      bet.exp = (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm.toAddMonoidHom.comp proj ∧
      bet.Λ = data.Λ ∧ 0 < (bet.Λ (1,0) / bet.Λ (0,1)).im ∧
      ∀ j : Fin 3,
        let Ω := threeShiftPeriods (E := fun _ => markedShort g₂ g₃) (fun _ => bet) (fun _ => hi) j
        data.quasi (1,0) = Ω 1 0 ∧ data.quasi (0,1) = Ω 1 1 ∧
        (∀ v, data.expV (bet.Λ v,data.quasi v) = 0) ∧
        (∀ z t, data.expV (z,t) = 0 ↔ ∃ v, bet.Λ v = z ∧ data.quasi v = t) := by
  let move := (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm
  refine firstTowerBetti data reference (move.toAddMonoidHom.comp proj) ?_
    (move.surjective.comp onto) arch
  intro z
  change move (proj z) = 0 ↔ _
  rw [← map_zero move, move.injective.eq_iff, ker]

#print axioms firstTowerMarked
end Q484.Crystal.NeroFirstCopy
