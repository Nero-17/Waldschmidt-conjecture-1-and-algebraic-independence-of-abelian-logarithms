import Q484.Crystal.ExceptionNeroFirstVeluTraceKernel
import Q484.Crystal.ExceptionNeroFirstVeluTraceIdentity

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

theorem firstVeluTraceFour {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (df : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ)
    (q : ℂ) (hq : base (data.projC q) ≠ 0)
    [Fintype base.ker] [DecidableEq base.ker]
    (a S : ℂ) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (first : ∀ v, (df v).1 = a*v.1)
    (second : ∀ v, (df v).2 = (S*v.1 + (Nat.card base.ker : ℂ)*v.2)/a)
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd' : ∀ z, other.S z ≠ 0 → HasDerivAt other.ζ (-other.X z) z)
    (trace : ∀ h : base.ker → ℂ, h 0 = 0 → (∀ t, data.projC (h t) = t.val) →
      (∀ t, t ≠ 0 → h t ∉ Set.range data.Λ) →
      ∀ z, base (data.projC z) ≠ 0 → (∀ t, z + h t ∉ Set.range data.Λ) →
      other.X (a*z) = ((∑ i, data.X (z+h i)) - S) / a^2) :
    ∀ z, data.expV z = 0 → other.expV (df z) = 0 := by
  refine firstVeluTraceKernel data other df base q hq a S ha uniform first second ?_
  intro h h0 rep off z hz _
  have avoid (w : ℂ) (hw : base (data.projC w) ≠ 0) (t : base.ker) :
      w + h t ∉ Set.range data.Λ := by
    intro mem
    have eq := congrArg base ((data.exactness (w + h t)).mpr mem)
    rw [map_add,rep,map_add,show base t.val = 0 from t.property,add_zero,map_zero] at eq
    exact hw eq
  exact firstVeluTraceIdentity data other base h avoid a S ha uniform hd hd' h0 off
    (fun w hw => trace h h0 rep off w hw (avoid w hw)) z hz

#print axioms firstVeluTraceFour
end Q484.Crystal.NeroFirstCopy
