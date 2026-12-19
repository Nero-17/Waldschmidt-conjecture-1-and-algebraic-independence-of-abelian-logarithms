import Q484.SingleCrystal.PhysicalDirection
import Q484.SignedOrders.Direction
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I


open Q484.Signed

open Module

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

variable {G N : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup N] [Module K N]

inductive SignedMarking (F : Type) [Field F] [CharZero F] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (s : Basis (Fin 2) K N) (v : N →ₗ[K] N)
    (Q : G →ₗ[ℚ] K) (R : G →ₗ[ℚ] G →ₗ[ℚ] K) (P : Basis I ℚ G) : Prop where
  | of_window {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (n : ℤ) (hn : n ≠ 0) (H : G → K)
    (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d) (b₂ : ℤ)
    (polar : ∀ j : J, R (P j.val.1) (P j.val.2) = heightPolar H (P j.val.1) (P j.val.2))
    (pair : ∀ j : J, (d : K)^2 * heightPolar H (P j.val.1) (P j.val.2) =
      g j - t j.val.1 * Q (d • P j.val.2) - (b₂ : K)/12 * Q (d • P j.val.1) * Q (d • P j.val.2))
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) : SignedMarking F s v Q R P
  | of_physical {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (n : ℤ) (hn : n ≠ 0) (H : G → K)
    (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d) (b₂ : ℤ)
    (polar : ∀ j : J, R (P j.val.1) (P j.val.2) = heightPolar H (P j.val.1) (P j.val.2))
    (pair : ∀ j : J, (d : K)^2 * heightPolar H (P j.val.1) (P j.val.2) =
      g j - t j.val.1 * Q (d • P j.val.2) - (b₂ : K)/12 * Q (d • P j.val.1) * Q (d • P j.val.2))
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U) : SignedMarking F s v Q R P

theorem SignedMarking.independent [IsAlgClosed K]
    (s : Basis (Fin 2) K N) (v : N →ₗ[K] N)
    (Q : G →ₗ[ℚ] K) (R : G →ₗ[ℚ] G →ₗ[ℚ] K) (hs : ∀ x y, R x y = R y x)
    (P : Basis I ℚ G) (p : ℕ) (hp : p.Prime) (data : SignedMarking F s v Q R P) :
    AlgebraicIndependent (matrixField F (LinearMap.toMatrix s s ((p : K)⁻¹ • v)))
      (directionEntries Q R hs P) := by
  cases data with
  | of_window r e f comm A href hvol n hn H t g d hd b₂ polar pair hsep e₀ U D m hu hD win =>
    exact (signed_direction_window r s e f v comm A href hvol p hp n hn Q R hs P H t g d hd b₂
      polar pair hsep e₀ U D m hu hD win).1
  | of_physical r e f comm A href hvol n hn H t g d hd b₂ polar pair hsep U hu data =>
    exact (signed_direction_physical r s e f v comm A href hvol p hp n hn Q R hs P H t g d hd b₂
      polar pair hsep U hu data).1

#print axioms SignedMarking.independent
end Q484.JointCrystal
