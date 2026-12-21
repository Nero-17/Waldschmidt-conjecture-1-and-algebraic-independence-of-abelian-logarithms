import Q484.Crystal.ExceptionNeroFirstPeriodPair
import Q484.HeightFull.MarkedArchClassical

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

theorem firstTowerKernel (z t : ℂ) :
    data.expV (z,t) = 0 ↔ ∃ v, data.Λ v = z ∧ data.quasi v = t := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (data.exactness z).mp (data.proj _ _ h)
    refine ⟨v,hv,sub_eq_zero.mp (data.vertical _ ?_)⟩
    have hp := data.periodV v
    rw [hv] at hp
    rw [show ((0 : ℂ), data.quasi v - t) = (z,data.quasi v) - (z,t) by simp,
      map_sub,hp,h,sub_zero]
  · rintro ⟨v,rfl,rfl⟩
    exact data.periodV v

theorem firstPeriodTower {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (f : E.ambientPoints ℂ →+ E'.ambientPoints ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 2) ℤ)
    (inj : Function.Injective other.Λ)
    (α : ℂ) (a : A 0 0 = α) (b : A 0 1 = 0)
    (hΛ : ∀ x y : ℤ, α * data.Λ (x,y) =
      other.Λ (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (natural : ∀ z w, other.expV (A 0 0*z + A 0 1*w,A 1 0*z + A 1 1*w) =
      f (data.expV (z,w))) :
    A * !![data.Λ (1,0),data.Λ (0,1);data.quasi (1,0),data.quasi (0,1)] =
      !![other.Λ (1,0),other.Λ (0,1);other.quasi (1,0),other.quasi (0,1)] *
        R.map (Int.castRingHom ℂ) :=
  firstPeriodPair data.expV other.expV f A R data.Λ other.Λ data.quasi other.quasi
    inj α a b hΛ data.periodV (firstTowerKernel other) natural

end Q484.Crystal.NeroFirstCopy
