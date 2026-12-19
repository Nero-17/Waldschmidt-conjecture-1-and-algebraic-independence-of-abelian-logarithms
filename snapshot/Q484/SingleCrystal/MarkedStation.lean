import Q484.SingleCrystal.MarkedWindow
import Q484.SingleCrystal.StationWindow

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Signed Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
variable {G N : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup N] [Module K N]
local notation "J" => PairIndex I
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem SignedMarking.of_station
    {s : Basis (Fin 2) K N} {v : N →ₗ[K] N}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (A : Matrix (Fin 2) (Fin 2) F)
    (p : ℕ) (hp : p.Prime) (frob : CurveFrobenius r s e f v A p)
    (n : ℤ) (hn : n ≠ 0) (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d)
    (W : WeierstrassCurve.Affine ℤ) (hs : ∀ x y, R x y = R y x)
    (marks : BernardiMarks W Q R P t g d)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveStationWindow e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) :
    SignedMarking F s v Q R P :=
  SignedMarking.of_orbit r e f A p hp frob n hn t g d hd W hs marks planes
    e₀ U D m hu hD data.orbit

#print axioms SignedMarking.of_station
end Q484.JointCrystal
