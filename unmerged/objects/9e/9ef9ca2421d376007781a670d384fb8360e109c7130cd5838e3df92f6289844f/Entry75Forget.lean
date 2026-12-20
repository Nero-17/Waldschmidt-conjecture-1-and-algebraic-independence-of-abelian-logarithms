import Q484.JointCrystal.Entry75Ideal

namespace Q484.JointCrystal
open Q484.Crystal Polynomial
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]

private theorem forgetMarks {R : Type*} [CommRing R] (f : R →+* K) (a b : R) (m : ι → K)
    (h : marksIdeal f a b m) : RingHom.ker f = Ideal.span {a,b} := by
  have eq : Ideal.map (MvPolynomial.C : R →+* MvPolynomial ι R) (Ideal.span {a,b}) =
      RingHom.ker (MvPolynomial.eval₂Hom f m) := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    exact h.symm
  ext p
  have e : MvPolynomial.C p ∈ RingHom.ker (MvPolynomial.eval₂Hom f m) ↔ p ∈ RingHom.ker f := by
    simp [RingHom.mem_ker]
  rw [← e, ← eq]
  constructor
  · intro hp
    simpa using MvPolynomial.mem_map_C_iff.mp hp 0
  · exact fun hp => Ideal.mem_map_of_mem _ hp

theorem entry75Forget {M : Matrix (Fin 2) (Fin 2) K} {t d : F} {m : ι → K}
    (h : entry75IdealStatement F M t d m) :
    HasTraceDetIdeal (eval₂RingHom (chartEval F (M 0 0) (M 0 1)) (M 1 0)) (M 1 1)
      (C (C X)) (C X) X (C (C (C t))) (C (C (C d))) := by
  letI : CommRing F[X] := inferInstance
  letI : CommRing F[X][X] := inferInstance
  letI : CommRing F[X][X][X] := inferInstance
  letI : CommRing F[X][X][X][X] := inferInstance
  unfold entry75IdealStatement at h
  exact forgetMarks (R := F[X][X][X][X]) _ _ _ m h

#print axioms entry75Forget
end Q484.JointCrystal
