import Q484.JointCrystal.Entry75Conclusion
import Q484.JointCrystal.Entry75IntegralDisc
import Q484.JointCrystal.Entry75Forget
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I

theorem entry75RowGen [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) K)
    (hb : B.det = 1) (ht' : T = B⁻¹ * A.map (algebraMap F K) * B)
    (t : ℤ) (d : ℕ)
    (diff : ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
    (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (a : K) l g) B U) :
    KatzOrbit F T ∧ AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) (originalMarks l g) := by
  have hsep := entry75IntegralDisc (K:=K) A t d ht hdeg diff
  have tests := originalMarks_tests a ha l g B (integerTests_by_degree _ B U hb hu data)
  have gen : KatzOrbit F T ∧ AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => (T) ij.1 ij.2))) (originalMarks l g) := by
    refine ⟨orbit_of_double_frame A (originalMarks l g) B T hb ht' hsep ?_,
      marked_over_frobenius_of_integer_tests A (originalMarks l g) B T hb ht' hsep tests⟩
    intro p hp n z
    exact (kernel_iff hb tests p).mp hp n _ (fiveShears_det z)
  exact gen

#print axioms entry75RowGen

theorem entry75RowPhysical [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) K)
    (hb : B.det = 1) (ht' : T = B⁻¹ * A.map (algebraMap F K) * B)
    (t : ℤ) (d : ℕ)
    (diff : ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
    (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (a : K) l g) B U) :
    entry75IdealStatement F T (t:F) (d:F) (originalMarks l g) := by
  have gen := entry75RowGen A B T hb ht' t d diff ht hdeg a ha l g U hu data
  have unit : IsUnit B.det := by rw [hb]; exact isUnit_one
  have tr : T.trace = algebraMap F K A.trace := by
    rw [ht', Matrix.trace_mul_comm _ B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B unit,
      Matrix.one_mul]
    simp [Matrix.trace_fin_two]
  have det : T.det = algebraMap F K A.det := by
    rw [ht', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hb, Ring.inverse_one,
      one_mul, mul_one]
    simp [Matrix.det_fin_two]
  exact entry75Ideal gen.1 (t:F) (d:F) (by rw [tr, ht]) (by rw [det, hdeg])
    (originalMarks l g) gen.2

#print axioms entry75RowPhysical
end Q484.JointCrystal

