import Q484.Crystal.FrameDirection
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

theorem entry75Physical [IsAlgClosed K]
    (action : CurveAction r s e f v A)
    (t : ℤ) (d : ℕ)
    (diff : ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
    (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (a : K) l g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U) :
    entry75IdealStatement F (LinearMap.toMatrix s' s' v) (t:F) (d:F) (originalMarks l g) := by
  obtain ⟨P, _, basis⟩ := entry75BasisActual F s s' v alg
  obtain ⟨_, _, tr, det⟩ := action.spec
  obtain ⟨comm, cols, vol⟩ := action.realize
  obtain ⟨_, hb, ht'⟩ := frame_direction r s e f v comm A cols vol
  let B := LinearMap.toMatrix s r e.symm.toLinearMap
  have hsep := entry75IntegralDisc (K:=K) A t d ht hdeg diff
  have tests := originalMarks_tests a ha l g B (integerTests_by_degree _ B U hb hu data)
  have gen : KatzOrbit F T ∧ AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => (T) ij.1 ij.2))) (originalMarks l g) := by
    refine ⟨orbit_of_double_frame A (originalMarks l g) B T hb ht' hsep ?_,
      marked_over_frobenius_of_integer_tests A (originalMarks l g) B T hb ht' hsep tests⟩
    intro p hp n z
    exact (kernel_iff hb tests p).mp hp n _ (fiveShears_det z)
  obtain ⟨yt, yd, orbit, marks⟩ := entry75Field P T _ basis (originalMarks l g) gen
  exact entry75Ideal orbit (t:F) (d:F) (by rw [yt, tr, ht]) (by rw [yd, det, hdeg])
    (originalMarks l g) marks

#print axioms entry75Physical
end Q484.JointCrystal

