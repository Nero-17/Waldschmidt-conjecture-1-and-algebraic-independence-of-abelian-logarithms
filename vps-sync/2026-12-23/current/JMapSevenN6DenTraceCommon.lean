import Q484.Projection.GGKFractions
import Q484.Projection.LocalizedClear
import Q484.Arch.TraceBasis

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection

set_option maxHeartbeats 1800000

theorem n6DenTraceCommon {X : Scheme.{0}} {U V : X.Opens} (hU : IsAffineOpen U)
    {R K L ι J : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsDomain Γ(X, U)] [Algebra R Γ(X, U)] [Module.Finite R Γ(X, U)]
    [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    [Algebra R K] [IsFractionRing R K] [Algebra Γ(X, U) L] [IsFractionRing Γ(X, U) L]
    [Algebra R L] [IsScalarTower R Γ(X, U) L] [IsScalarTower R K L]
    [Fintype ι] [DecidableEq ι] [Finite J]
    (b : Module.Basis ι K L) (basis : ι → Γ(X, U))
    (hb : ∀ i, algebraMap Γ(X, U) L (basis i) = b i)
    (A : Matrix ι ι R) (hA : (algebraMap R K).mapMatrix A = Algebra.traceMatrix K b)
    (δ : Γ(X, U)) (hδ : algebraMap R Γ(X, U) A.det = δ) (hne : δ ≠ 0)
    (h : X.basicOpen δ ≤ V) (s : J → Γ(X, V)) :
    let q := algebraMap R Γ(X, U)
    let res := X.presheaf.map (homOfLE (X.basicOpen_le δ)).op
    let val := X.presheaf.map (homOfLE h).op
    ∃ (n : ℕ) (y : J → Γ(X, U)) (v : J → ι → R),
      q A.det ≠ 0 ∧ ∀ j,
      res (y j) = res (δ^n) * val (s j) ∧
      (∀ i, algebraMap R K (v j i) = Algebra.trace K L (b i * algebraMap Γ(X, U) L (y j))) ∧
      (∑ i, q (∑ k, A.adjugate i k * v j k) * basis i) = δ * y j ∧
      res (∑ i, q (∑ k, A.adjugate i k * v j k) * basis i) =
        res (δ^(n+1)) * val (s j) := by
  intro q res val
  obtain ⟨n,y,hy⟩ := ggk_fractions hU δ h s
  have integral (x : Γ(X, U)) : IsIntegral R (algebraMap Γ(X, U) L x) :=
    (Algebra.IsIntegral.isIntegral (R := R) x).map (IsScalarTower.toAlgHom R Γ(X, U) L)
  have regular (j : J) (i : ι) : ∃ r : R,
      algebraMap R K r = Algebra.trace K L (b i * algebraMap Γ(X, U) L (y j)) := by
    rw [← hb i, ← map_mul]
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (integral (basis i * y j)))
  choose v hv using regular
  refine ⟨n,y,v,hδ.trans_ne hne,fun j => ⟨hy j,hv j,?_,?_⟩⟩
  · exact (trace_clear b basis hb (y j) A (v j) hA (hv j)).trans
      (congrArg (fun x => x * y j) hδ)
  · have eq : (∑ i, q (∑ k, A.adjugate i k * v j k) * basis i) = δ * y j :=
      (trace_clear b basis hb (y j) A (v j) hA (hv j)).trans
        (congrArg (fun x => x * y j) hδ)
    have eqy : res (y j) = res (δ^n) * val (s j) := hy j
    rw [eq, map_mul, eqy, ← mul_assoc, ← map_mul, pow_succ']

#print axioms n6DenTraceCommon
end Q484.Projection
