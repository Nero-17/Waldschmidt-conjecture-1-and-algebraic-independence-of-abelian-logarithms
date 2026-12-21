import GridY

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry Q484.Division Q484.Readout

set_option backward.isDefEq.respectTransparency false

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) (Ω : Type) [Field Ω]
    [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] {d N : ℕ} [NeZero N]

theorem gridSampleQ (σ : F →ₐ[K] L) (P : E.points) (Q : fieldRows E.total F)
    (hQ : N • towerPoints K F Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) P) :
    N • receivingPoints E σ Q = restrictPoints E.total (fieldPointArrow K L) P := by
  have h : N • Q = restrictPoints E.total (fieldPointArrow K F) P := by
    apply towerPoints_injective K F Ω E.total
    rw [map_nsmul, hQ]
    exact (restrict_base E (towerArrow K F Ω) P).symm
  rw [← map_nsmul, h]
  exact restrict_base E (receivingArrow σ) P

theorem gridSampleQRows (σ : F →ₐ[K] L) (P : E.points) (Q : fieldRows E.total F)
    (label : (Fin d → ZMod N) →+ fieldRows E.total F)
    (hQ : N • towerPoints K F Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) P)
    (x : FullGrid (Fin d) N) :
    N • receivingPoints E σ (gridBlock Q label x none) =
      x.1.val • restrictPoints E.total (fieldPointArrow K L) P :=
  gridSampleY E σ P Q label (gridSampleQ E Ω σ P Q hQ) x

end Q484.Main
#print axioms Q484.Main.gridSampleQ
#print axioms Q484.Main.gridSampleQRows
