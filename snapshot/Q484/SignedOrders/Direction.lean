import Q484.JointCrystal.CurveBernardiTransport
import Q484.Signed.DirectionGlobal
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

theorem signed_direction_window [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0)
    {G : Type} [AddCommGroup G] [Module ℚ G] (Q : G →ₗ[ℚ] K)
    (R : G →ₗ[ℚ] G →ₗ[ℚ] K) (hs : ∀ x y, R x y = R y x)
    (P : Basis I ℚ G) (H : G → K)
    (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d) (b₂ : ℤ)
    (polar : ∀ j : J, R (P j.val.1) (P j.val.2) = heightPolar H (P j.val.1) (P j.val.2))
    (pair : ∀ j : J, (d : K)^2 * heightPolar H (P j.val.1) (P j.val.2) =
      g j - t j.val.1 * Q (d • P j.val.2) - (b₂ : K)/12 * Q (d • P j.val.1) * Q (d • P j.val.2))
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) :
    let T := LinearMap.toMatrix s s v
    let φ := LinearMap.toMatrix s s ((p : K)⁻¹ • v)
    AlgebraicIndependent (matrixField F φ) (directionEntries Q R hs P) ∧
      ∃ α β : matrixField F φ, (α : K) = φ 0 0 ∧ (β : K) = φ 1 0 ∧
        (α : K) = T 0 0 / (p : K) ∧ (β : K) = T 1 0 / (p : K) := by
  intro T φ
  let h : Sym2 I → K := Sym2.lift ⟨fun i j => R (P i) (P j), fun _ _ => hs _ _⟩
  refine curve_bernardi_transport r s e f v comm A href hvol p hp n hn Q.toAddMonoidHom
    (fun i => P i) H t g h d hd b₂ ?_ pair hsep e₀ U D m hu hD data
  intro j
  exact polar j

#print axioms signed_direction_window
end Q484.JointCrystal
