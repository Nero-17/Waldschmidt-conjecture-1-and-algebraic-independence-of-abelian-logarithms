import Q484.JointCrystal.Entry75Integral
import Q484.JointCrystal.Entry75Variables
import Q484.JointCrystal.Entry75QuadLift
import Q484.JointCrystal.Entry75QuadCoeffs
import Q484.JointCrystal.Entry75Betti
import Q484.CrystalFull.TransportExact
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

set_option maxHeartbeats 2800000
theorem entry75BettiLift [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]
    (action : CurveAction r s e f v A)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A) (ns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    (t : ℤ) (d : ℕ) (quad : ∀ P, α (α P) - t • α P + d • P = 0)
    (σ : F →+* ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : B.det ≠ 0) (inter : B * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * B)
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v) (t:F) (d:F) (originalMarks l g) := by
  have sep := entry75Difference E lift (entry75PullGeometry E α ns) (fun u fin => transport_exact u fin)
  have rel := entry75QuadLift E α ns lift t d quad
  have nonscalar := entry75Betti σ A B X hb inter t d rel sep
  obtain ⟨ht, hd'⟩ := entry75QuadCoeffs A t d nonscalar rel
  exact entry75Sum (entry75Integral action t d sep ht hd' s' alg a ha l g e₀ U D m hu hd data)

#print axioms entry75BettiLift
end Q484.JointCrystal
