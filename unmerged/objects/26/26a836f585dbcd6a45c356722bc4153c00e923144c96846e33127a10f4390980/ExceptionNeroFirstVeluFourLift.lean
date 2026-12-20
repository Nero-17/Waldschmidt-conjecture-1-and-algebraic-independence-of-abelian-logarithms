import Q484.Crystal.ExceptionNeroFirstVeluTraceFourDF
import Q484.Crystal.ExceptionNeroFirstVeluMatrixLift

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

theorem firstVeluFourLift {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (j : Fin 4)
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ)
    (q : ℂ) (hq : base (data.projC q) ≠ 0)
    [Fintype base.ker] [DecidableEq base.ker]
    (a S : L) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (algebraMap L ℂ a*z))
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd' : ∀ z, other.S z ≠ 0 → HasDerivAt other.ζ (-other.X z) z)
    (trace : ∀ h : base.ker → ℂ, h 0 = 0 → (∀ t, data.projC (h t) = t.val) →
      (∀ t, t ≠ 0 → h t ∉ Set.range data.Λ) →
      ∀ z, base (data.projC z) ≠ 0 → (∀ t, z + h t ∉ Set.range data.Λ) →
      other.X (algebraMap L ℂ a*z) = ((∑ i, data.X (z+h i)) - algebraMap L ℂ S) / (algebraMap L ℂ a)^2) :
    ∀ z, data.expV z = 0 → other.expV (firstPeriodVeluDF (firstVeluMatrixLift j a S (Nat.card base.ker : L)) (firstQuotientScale j) z) = 0 := by
  have hn : algebraMap L ℂ a ≠ 0 := (map_ne_zero (algebraMap L ℂ)).mpr ha
  have sc := firstVeluMatrixLift_scale j a S (Nat.card base.ker : L)
  have entry (i k : Fin 2) :
      (firstQuotientScale j : L) * firstVeluMatrixLift j a S (Nat.card base.ker : L) i k =
        (!![a,0;S/a,(Nat.card base.ker : L)/a] : Matrix (Fin 2) (Fin 2) L) i k :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M i k) sc
  refine firstVeluTraceFourDF data other (firstVeluMatrixLift j a S (Nat.card base.ker : L))
    j base q hq (algebraMap L ℂ a) (algebraMap L ℂ S) hn uniform ?_
    (firstVeluMatrixLift_zero _ _ _ _) ?_ ?_ hd hd' trace
  · rw [entry]
    rfl
  · rw [entry]
    change algebraMap L ℂ a * algebraMap L ℂ (S/a) = _
    rw [map_div₀, mul_comm, div_mul_cancel₀ _ hn]
  · rw [entry]
    change algebraMap L ℂ a * algebraMap L ℂ ((Nat.card base.ker : L)/a) = _
    rw [map_div₀, mul_comm, div_mul_cancel₀ _ hn, map_natCast]

#print axioms firstVeluFourLift
end Q484.Crystal.NeroFirstCopy
