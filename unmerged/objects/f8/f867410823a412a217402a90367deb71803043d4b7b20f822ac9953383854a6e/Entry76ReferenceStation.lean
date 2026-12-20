import Q484.JointCrystal.Entry75Reference
import Q484.Katz.Entry76Window

open NumberField
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal Q484.Height Q484.Criterion Q484.Readout Module
set_option maxHeartbeats 2000000
variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
    [Algebra F K] [DecidableEq F]

theorem entry76ReferenceStation
    {I : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (E : WeierstrassCurve F) [E.IsElliptic] (G : Module.End F (transportH1 E))
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12))
    (ι : transportH1 E →ₛₗ[algebraMap F K] M)
    (h₀ : r 0 = ι ((traceTransportBasis E.toAffine).equiv (1,0)))
    (h₁ : r 1 = ι ((traceTransportBasis E.toAffine).equiv (-(E.b₂/12),1)))
    (base : ∀ x, f (ι x) = ι (G x)) (comm : ∀ x, v (e x) = e (f x))
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (hs : cup (s 0) (s 1) = 1) (hr : cup (e (r 0)) (e (r 1)) = 1)
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (station : CurveStationWindow e₀ (scaledMarks (a : K) l g)
      (LinearMap.toMatrix r s e.toLinearMap).transpose U (rawFrame U D m)) :
    Entry76Window A (LinearMap.toMatrix s s v) :=
  Entry76Window.mkStation (entry75Reference E G r s e f v A eq ι h₀ h₁ base comm cup alt hs hr)
    rfl a ha l g planes e₀ U D m hu hd station

#print axioms entry76ReferenceStation
end Q484.Katz
