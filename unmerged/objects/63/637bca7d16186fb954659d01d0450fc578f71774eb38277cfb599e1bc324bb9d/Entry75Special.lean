import Q484.JointCrystal.Entry75BettiLift
import Q484.JointCrystal.Entry75QuadReduce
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
theorem entry75Special {H : Type*} [AddCommGroup H] [Nontrivial H] [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]
    (action : CurveAction r s e f v A)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A)
    (β : AddMonoid.End H) (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (comm : ∀ P, red (α P) = β (red P)) (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    (t : ℤ) (d : ℕ) (quad : ∀ P, β (β P) - t • β P + d • P = 0)
    (σ : F →+* ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : B.det ≠ 0) (inter : B * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * B)
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v) (t:F) (d:F) (originalMarks l g) := by
  have rational : TraceRationalMap α := by
    obtain ⟨inst, atlas, u, G, hu, _, _⟩ := lift
    letI := inst
    obtain ⟨P, Q, _, ev⟩ := trace_formula_exists atlas α u hu
    exact ⟨P, Q, ev⟩
  have non : ∀ n : ℤ, ∃ x, α x ≠ n • x := by
    intro n
    obtain ⟨y, hy⟩ := ns n
    obtain ⟨x, rfl⟩ := surj y
    refine ⟨x, fun eq => hy ?_⟩
    rw [← comm, eq, map_zsmul]
  have relation := entry75QuadLiftFromReduction E α rational β red surj comm t d quad
  exact entry75BettiLift action E α lift non t d relation σ B X hb inter
    s' alg a ha l g e₀ U D m hu hd data

#print axioms entry75Special
end Q484.JointCrystal
