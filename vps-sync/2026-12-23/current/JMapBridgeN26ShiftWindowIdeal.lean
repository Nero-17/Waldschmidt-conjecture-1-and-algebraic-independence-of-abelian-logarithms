import JMapTowerN26IntegralShiftDegree
import Q484.JointCrystal.Entry75Integral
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

/- N26distinct: at the call to n26ShiftWindowIdeal replace action, ht and hd
   by the N23/U15 comparison on the same α and A. Replace data by N24's
   window for the very same inverse comparison matrix and scaled marks.
   The shift proof below supplies the discriminant input. The entry75Integral
   call passes the window to entry75Window (N26generic) and the algebraic
   change of basis to entry75BasisActual (N26basis). -/
theorem n26ShiftWindowIdeal [IsAlgClosed K] {R : Type*} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (α : R) (ns : ∀ z : ℤ, α ≠ (z : R)) (t : ℤ)
    (traceEq : α + dual α = (t : R))
    (action : CurveAction r s e f v A)
    (ht : A.trace = (t:F)) (hd : A.det = (deg α : F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75IdealStatement F (LinearMap.toMatrix s' s' v) (t:F) (deg α:F)
      (originalMarks l g) := by
  have shifts := ((n26IntegralShiftDegree.{_, 0, 0} dual fixInt deg norm pos α ns t traceEq).2.2
    F A ht hd).1
  have hp : 0 < deg α := pos α (by simpa using ns 0)
  have hcast : ((deg α).toNat : F) = (deg α : F) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  have result := entry75Integral action t (deg α).toNat (fun n => (shifts n).2)
    ht (hd.trans hcast.symm) s' alg a ha l g e₀ U D m hu hD data
  rw [hcast] at result
  exact result

#print axioms n26ShiftWindowIdeal
end Q484.JointCrystal
