import Q484.CrystalFull.TransportDoubleGeneric
import Q484.CrystalFull.TransportChangePull

namespace Q484.Crystal
universe u
variable {k : Type u} [Field k] [CharZero k]
set_option maxHeartbeats 2300000

def transportCohomRealizes (X Y : WeierstrassCurve k) [X.IsElliptic] [Y.IsElliptic]
    (f : X.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField)
    (F : transportH1 X →ₗ[k] transportH1 Y) : Prop :=
  ∀ p, transportGenericPull X.toAffine Y.toAffine f p
    ((traceTransportBasis Y.toAffine).equiv.symm (F ((traceTransportBasis X.toAffine).equiv p)))

theorem transport_cohom_square (X Y : WeierstrassCurve k) [X.IsElliptic] [Y.IsElliptic]
    {f : X.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField}
    {u : X.toAffine.FunctionField →ₐ[k] X.toAffine.FunctionField}
    {v : Y.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField}
    {F : transportH1 X →ₗ[k] transportH1 Y}
    {U : Module.End k (transportH1 X)} {V : Module.End k (transportH1 Y)}
    (comm : v.comp f = f.comp u) (hf : transportCohomRealizes X Y f F)
    (hu : transportCohomRealizes X X u U) (hv : transportCohomRealizes Y Y v V) :
    V.comp F = F.comp U := by
  let P := (traceTransportBasis X.toAffine).equiv
  let Q := (traceTransportBasis Y.toAffine).equiv
  apply LinearMap.ext
  intro w
  obtain ⟨p,rfl⟩ := P.surjective w
  apply Q.symm.injective
  have h := transport_generic_square X.toAffine Y.toAffine f u v comm
    (hf p) (hv (Q.symm (F (P p)))) (hu p) (hf (P.symm (U (P p))))
  change Q.symm (V (Q (Q.symm (F (P p))))) = Q.symm (F (P (P.symm (U (P p))))) at h
  rw [Q.apply_symm_apply,P.apply_symm_apply] at h
  exact h

theorem transport_cohom_unique (X Y : WeierstrassCurve k) [X.IsElliptic] [Y.IsElliptic]
    {f : X.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField}
    {F G : transportH1 X →ₗ[k] transportH1 Y}
    (hf : transportCohomRealizes X Y f F) (hg : transportCohomRealizes X Y f G) : F = G := by
  apply LinearMap.ext
  intro w
  obtain ⟨p,rfl⟩ := (traceTransportBasis X.toAffine).equiv.surjective w
  exact (traceTransportBasis Y.toAffine).equiv.symm.injective
    (transport_generic_pull_unique X.toAffine Y.toAffine f (hf p) (hg p))

end Q484.Crystal
