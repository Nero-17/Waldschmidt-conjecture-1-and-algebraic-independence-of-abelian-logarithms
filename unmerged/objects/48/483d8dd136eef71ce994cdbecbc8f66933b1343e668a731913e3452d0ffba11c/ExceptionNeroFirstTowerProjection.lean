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

noncomputable def firstTowerProjection (data : MarkedArchClassical E e s c g₂)
    (g₃ : L) (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point) :
    ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point :=
  (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
    (u.toAddMonoidHom.comp data.projC)

theorem firstTowerProjection_spec (data : MarkedArchClassical E e s c g₂)
    (g₃ : L) (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point) :
    (∀ z, firstTowerProjection data g₃ u z = 0 ↔ ∃ a, data.Λ a = z) ∧
      Function.Surjective (firstTowerProjection data g₃ u) := by
  let move := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  refine ⟨?_,move.surjective.comp (u.surjective.comp data.onto)⟩
  intro z
  change move (u (data.projC z)) = 0 ↔ _
  rw [← map_zero move, move.injective.eq_iff, ← map_zero u, u.injective.eq_iff, data.exactness]

#print axioms firstTowerProjection_spec
end Q484.Crystal.NeroFirstCopy
