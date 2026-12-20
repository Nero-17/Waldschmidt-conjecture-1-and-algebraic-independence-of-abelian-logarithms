import Q484.JointCrystal.Entry75Conclusion
import Q484.JointCrystal.Entry75BasisActual
import Q484.JointCrystal.Entry75IntegralDisc
import Q484.JointCrystal.Entry75Forget
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem entry75Integral [IsAlgClosed K]
    (action : CurveAction r s e f v A)
    (t : ℤ) (d : ℕ)
    (diff : ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
    (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75IdealStatement F (LinearMap.toMatrix s' s' v) (t:F) (d:F) (originalMarks l g) := by
  obtain ⟨P, _, basis⟩ := entry75BasisActual F s s' v alg
  obtain ⟨inter, hl, tr, det⟩ := action.spec
  have gen := entry75Window a ha l g A L T hl inter
    (entry75IntegralDisc (K:=K) A t d ht hdeg diff) e₀ U D m hu hd data
  obtain ⟨yt, yd, orbit, marks⟩ := entry75Field P T _ basis (originalMarks l g) gen
  exact entry75Ideal orbit (t:F) (d:F) (by rw [yt, tr, ht]) (by rw [yd, det, hdeg])
    (originalMarks l g) marks

#print axioms entry75Integral
end Q484.JointCrystal

