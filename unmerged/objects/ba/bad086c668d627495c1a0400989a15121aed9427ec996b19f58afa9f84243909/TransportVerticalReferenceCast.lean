import Q484.CrystalFull.TransportVerticalReference
import Q484.CrystalFull.TransportSourceOver
namespace Q484.Crystal
universe u
variable {O F : Type u} [CommRing O] [Field F] [Algebra O F]
set_option maxHeartbeats 2000000

theorem transport_vertical_reference_cast {D Y : WeierstrassCurve F}
    (h : D = Y) (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    {n : ℕ} (given :
      letI : Algebra O D.toAffine.FunctionField :=
        ((algebraMap F D.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
      let X := traceGenericX D.toAffine
      let Z := traceGenericY D.toAffine
      ∃ d e b, TransportReferenceIntegral O X Z (v X) (v Z) d e b n) :
    letI : Algebra O Y.toAffine.FunctionField :=
      ((algebraMap F Y.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    let X := traceGenericX Y.toAffine
    let Z := traceGenericY Y.toAffine
    ∃ d e b, TransportReferenceIntegral O X Z
      (transportPullCast h v X) (transportPullCast h v Z) d e b n := by
  subst Y
  exact given

theorem transport_vertical_reference_after {E D Y : WeierstrassCurve F}
    (h : D = Y) (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : E.toAffine.FunctionField}
    (hx : f (traceGenericX D.toAffine) = x) (hy : f (traceGenericY D.toAffine) = y)
    {d e b : E.toAffine.FunctionField} {n : ℕ}
    (given :
      letI : Algebra O E.toAffine.FunctionField :=
        ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
      TransportReferenceIntegral O x y (u x) (u y) d e b n) :
    letI : Algebra O Y.toAffine.FunctionField :=
      ((algebraMap F Y.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    let X := traceGenericX Y.toAffine
    let Z := traceGenericY Y.toAffine
    ∃ d e b, TransportReferenceIntegral O X Z
      (transportPullCast h v X) (transportPullCast h v Z) d e b n := by
  apply transport_vertical_reference_cast (O:=O) (n:=n) h v
  letI : Algebra O E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  letI : Algebra O D.toAffine.FunctionField :=
    ((algebraMap F D.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  letI : IsScalarTower O F E.toAffine.FunctionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    rfl
  letI : IsScalarTower O F D.toAffine.FunctionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    rfl
  exact ⟨_,_,_,transport_vertical_reference_conj (O:=O) f u v comm hx hy given⟩
#print axioms transport_vertical_reference_after
end Q484.Crystal

