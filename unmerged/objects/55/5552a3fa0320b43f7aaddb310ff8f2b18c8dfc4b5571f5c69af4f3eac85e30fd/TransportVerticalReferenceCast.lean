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
  let g : E.toAffine.FunctionField →ₐ[O] D.toAffine.FunctionField :=
    { f.symm.toAlgHom.toRingHom with
      commutes' := fun z => f.symm.commutes (algebraMap O F z) }
  have eq (z : D.toAffine.FunctionField) : g (u (f z)) = v z := by
    change f.symm (u (f z)) = v z
    apply f.injective
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun comm z
  have inv (z : D.toAffine.FunctionField) : g (f z) = z := f.symm_apply_apply z
  subst x y
  have H := transport_vertical_reference_map g given
  rw [eq,eq,inv,inv] at H
  exact ⟨_,_,_,H⟩
#print axioms transport_vertical_reference_after
end Q484.Crystal

