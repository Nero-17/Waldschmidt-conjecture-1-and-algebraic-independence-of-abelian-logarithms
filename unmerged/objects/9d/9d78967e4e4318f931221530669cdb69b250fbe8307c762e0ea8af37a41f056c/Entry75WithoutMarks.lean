import Q484.JointCrystal.Entry75Realization
import Q484.JointCrystal.Entry75BasisActual

import Q484.JointCrystal.Entry75Forget
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Module Polynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
theorem entry75WithoutMarks [IsAlgClosed K] {R : Type*} [DivisionRing R] [CharZero R]
    (action : CurveAction r s e f v A)
    (x : R) (t : ℤ) (d : ℕ) (ρ : R →+* Matrix (Fin 2) (Fin 2) F) (realize : ρ x = A)
    (ns : ∀ q : ℚ, x ≠ ↑q) (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    let Y := LinearMap.toMatrix s' s' v
    HasTraceDetIdeal (eval₂RingHom (chartEval F (Y 0 0) (Y 0 1)) (Y 1 0)) (Y 1 1)
      (C (C X)) (C X) X (C (C (C (t:F)))) (C (C (C (d:F)))) := by
  obtain ⟨P, _, basis⟩ := entry75BasisActual F s s' v alg
  exact entry75Forget (entry75Realization action x t d ρ realize ns ht hdeg P _ basis
    a ha l g e₀ U D m hu hd data)

#print axioms entry75WithoutMarks
end Q484.JointCrystal
