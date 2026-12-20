import Q484.JointCrystal.Entry75SpecialCoeffs
import Q484.JointCrystal.Entry75Integral
import Q484.JointCrystal.Entry75Variables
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
theorem entry75Columns {H : Type*} [AddCommGroup H] [Nontrivial H] [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]
    (action : CurveAction r s e f v A.transpose)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A)
    (β : AddMonoid.End H) (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (comm : ∀ P, red (α P) = β (red P)) (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    (δ : AddMonoid.End H) (d b : ℕ) (dual : ∀ P, δ (β P) = d • P)
    (diff : ∀ P, (1 - δ) ((1 - β) P) = b • P)
    (σ : F →+* ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : B.det ≠ 0) (inter : B * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * B)
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v) ((((d:ℤ)+1-b):ℤ):F) (d:F) (originalMarks l g) := by
  obtain ⟨ht, hd', sep⟩ := entry75SpecialCoeffs E α lift β red surj comm ns _ d
    (entry75Dual β δ d b dual diff) σ B X hb inter
  have sep' (n : ℤ) : (A.transpose - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by
    simpa using (show (A - (n : Matrix (Fin 2) (Fin 2) F)).transpose.det ≠ 0 by
      rw [Matrix.det_transpose]; exact sep n)
  exact entry75Sum (entry75Integral action ((d:ℤ)+1-b) d sep'
    (by rw [Matrix.trace_transpose, ht]) (by rw [Matrix.det_transpose, hd'])
    s' alg a ha l g e₀ U D m hu hd data)

#print axioms entry75Columns
end Q484.JointCrystal
