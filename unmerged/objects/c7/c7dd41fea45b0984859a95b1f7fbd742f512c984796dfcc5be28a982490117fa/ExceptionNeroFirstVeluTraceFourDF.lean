import Q484.Crystal.ExceptionNeroFirstVeluTraceFour
import Q484.MixedSlots.FirstVeluTraceDF

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open Filter Topology Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluTraceFourDF {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (A : Matrix (Fin 2) (Fin 2) L) (j : Fin 4)
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ)
    (q : ℂ) (hq : base (data.projC q) ≠ 0)
    [Fintype base.ker] [DecidableEq base.ker]
    (a S : ℂ) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (scale : algebraMap L ℂ ((firstQuotientScale j : L) * A 0 0) = a)
    (zeroEntry : A 0 1 = 0)
    (lower : a * algebraMap L ℂ ((firstQuotientScale j : L) * A 1 0) = S)
    (diag : a * algebraMap L ℂ ((firstQuotientScale j : L) * A 1 1) = (Nat.card base.ker : ℂ))
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd' : ∀ z, other.S z ≠ 0 → HasDerivAt other.ζ (-other.X z) z)
    (trace : ∀ h : base.ker → ℂ, h 0 = 0 → (∀ t, data.projC (h t) = t.val) →
      (∀ t, t ≠ 0 → h t ∉ Set.range data.Λ) →
      ∀ z, base (data.projC z) ≠ 0 → (∀ t, z + h t ∉ Set.range data.Λ) →
      other.X (a*z) = ((∑ i, data.X (z+h i)) - S) / a^2) :
    ∀ z, data.expV z = 0 → other.expV (firstPeriodVeluDF A (firstQuotientScale j) z) = 0 := by
  rw [Nat.card_eq_fintype_card] at diag
  obtain ⟨first,second⟩ := firstVeluTraceDF (H := base.ker) A j a S ha scale zeroEntry lower diag
  refine firstVeluTraceFour data other (firstPeriodVeluDF A (firstQuotientScale j))
    base q hq a S ha uniform first ?_ hd hd' trace
  rw [Nat.card_eq_fintype_card]
  exact second

#print axioms firstVeluTraceFourDF
end Q484.Crystal.NeroFirstCopy
