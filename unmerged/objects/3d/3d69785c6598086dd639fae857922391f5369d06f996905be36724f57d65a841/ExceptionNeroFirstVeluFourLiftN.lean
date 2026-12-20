import Q484.Crystal.ExceptionNeroFirstVeluFourLift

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

theorem firstVeluFourLiftN {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    (a S N : L) (card : (Nat.card base.ker : L) = N) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (algebraMap L ℂ a*z))
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd' : ∀ z, other.S z ≠ 0 → HasDerivAt other.ζ (-other.X z) z)
    (trace : ∀ h : base.ker → ℂ, h 0 = 0 → (∀ t, data.projC (h t) = t.val) →
      (∀ t, t ≠ 0 → h t ∉ Set.range data.Λ) →
      ∀ z, base (data.projC z) ≠ 0 → (∀ t, z + h t ∉ Set.range data.Λ) →
      other.X (algebraMap L ℂ a*z) = ((∑ i, data.X (z+h i)) - algebraMap L ℂ S) / (algebraMap L ℂ a)^2) :
    ∀ z, data.expV z = 0 → other.expV (firstPeriodVeluDF (firstVeluMatrixLift j a S N) (firstQuotientScale j) z) = 0 := by
  rw [← card]
  exact firstVeluFourLift data other j base q hq a S ha uniform hd hd' trace

theorem firstVeluFourLiftFamily {I L : Type} [Field L]
    {G T : I × Fin 4 → Type} [∀ l, AddCommGroup (G l)] [∀ l, AddCommGroup (T l)]
    (base : ∀ l, G l →+ T l) (a S N : I × Fin 4 → L)
    (card : ∀ l, (Nat.card (base l).ker : L) = N l) :
    (fun l : I × Fin 4 => firstVeluMatrixLift l.2 (a l) (S l) (Nat.card (base l).ker : L)) =
      (fun l : I × Fin 4 => firstVeluMatrixLift l.2 (a l) (S l) (N l)) := by
  funext l
  rw [card l]

#print axioms firstVeluFourLiftN
#print axioms firstVeluFourLiftFamily
end Q484.Crystal.NeroFirstCopy
