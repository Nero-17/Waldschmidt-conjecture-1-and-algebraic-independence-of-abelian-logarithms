import Q484.CrystalFull.TransportAvoidKernelEmbedding
import Q484.CrystalFull.TransportAvoidKernelChartAction
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Filter WeierstrassCurve.Affine
variable {O k K : Type*} [CommRing O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O E.toAffine.FunctionField]
    {R : Subalgebra O E.toAffine.FunctionField} {v : R →+* k}
    (ι : O →+* K) (ρ : O →+* k)
    (hc : ∀ c : O, TransportAt v (algebraMap K E.toAffine.FunctionField (ι c)) (ρ c))
    (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
set_option maxHeartbeats 1400000

variable [DecidableEq k] [IsAlgClosed k] [Infinite k]

include hp in
theorem transport_vertical_action_of_pull (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red) (ar : affineReduction ι ρ E.toAffine D.toAffine red)
    (compat : ∀ z, red (a z) = β (red z))
    (W : WeierstrassCurve O) (ge : W.map ι = E) (gd : W.map ρ = D)
    (B : WeierstrassCurve.Affine O) {L : Type*} [CommRing L] [Algebra O L]
    [Algebra B.CoordinateRing L] [IsScalarTower O B.CoordinateRing L] (F : L →ₐ[O] E.toAffine.FunctionField)
    (inj : Function.Injective F)
    (fc : ∀ i, algebraMap O E.toAffine.FunctionField i = algebraMap K E.toAffine.FunctionField (ι i))
    (c : O) (i : B.CoordinateRing →ₐ[O] E.toAffine.FunctionField)
    (l : B.CoordinateRing →ₐ[O] L)
    (fi : ∀ x, F (algebraMap B.CoordinateRing L x) = i x)
    (fl : ∀ x, F (l x) = p (i x))
    (hx : i (traceFrobX B) = traceGenericX E.toAffine)
    (hy : i (traceFrobY B) = traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField (ι c)) :
    ∀ᶠ P in cofinite, ∀ h : L →+* k,
      (∀ j, h (algebraMap B.CoordinateRing L (algebraMap O B.CoordinateRing j)) = ρ j) →
      h (pdLocX B L) = affineCoords D.toAffine P false →
      h (pdLocY B L) = affineCoords D.toAffine P true - ρ c →
      h (l (traceFrobX B)) = affineCoords D.toAffine (β P) false ∧
      h (l (traceFrobY B)) = affineCoords D.toAffine (β P) true - ρ c := by
  have hu := (fl (traceFrobX B)).trans (congrArg p hx)
  have hv := (fl (traceFrobY B)).trans (congrArg p hy)
  rw [map_sub,p.commutes] at hv
  have act := transport_vertical_action_of_embedding ι ρ A a p hp T g β gb red surj ar compat
    W ge gd F inj (fun j => (F.commutes j).trans (fc j)) c (pdLocX B L) (pdLocY B L)
    (l (traceFrobX B)) (l (traceFrobY B)) ((fi _).trans hx) ((fi _).trans hy) hu hv
  filter_upwards [act] with P H
  intro h hc'
  exact H h (fun j => by rw [IsScalarTower.algebraMap_apply O B.CoordinateRing L]; exact hc' j)
#print axioms transport_vertical_action_of_pull
end Q484.Crystal
