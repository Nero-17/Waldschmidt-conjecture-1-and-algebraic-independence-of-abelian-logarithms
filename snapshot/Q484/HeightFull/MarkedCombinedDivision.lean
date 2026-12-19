import Q484.HeightFull.AbscissaOrbit
import Q484.HeightFull.MarkedDeletion

namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
    {G B U : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup U]
    (Q : G) (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N)
    (p : G →+ (I → B)) (t : U →+ B)

theorem markedCombinedDivision (R : I → B) (hR : p (N • Q) = R) (z : Fin d → ZMod N) :
    ∀ i, N • orbitShiftActual e Q basis β p t z i =
      (z (e.symm .scalar)).val • combined R (fun _ _ => 0) i := by
  rintro (i | u)
  · rw [orbitShiftActual_marked_mul, hR]
    rfl
  · rw [orbitShiftActual_pure_mul]
    exact (smul_zero _).symm

theorem markedCombinedProjection {B' : Type} [AddCommGroup B'] (π : B →+ B')
    (z : Fin d → ZMod N) (i : I ⊕ (Bool × Fin 2)) :
    π (orbitShiftActual e Q basis β p t z i) =
      orbitShiftActual e Q basis β
        (AddMonoidHom.pi (fun i => π.comp ((Pi.evalAddMonoidHom _ i).comp p)))
        (π.comp t) z i := by
  cases i <;> rfl

#print axioms markedCombinedDivision
#print axioms markedCombinedProjection
end Q484.HeightFull
