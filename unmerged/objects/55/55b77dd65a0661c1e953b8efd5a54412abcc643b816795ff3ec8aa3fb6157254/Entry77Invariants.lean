import Q484.CrystalFull.JetStandardBase
import Q484.Katz.Entry77Gauge
namespace Q484.Katz
open Polynomial Q484.CrystalFull
noncomputable section
set_option maxHeartbeats 2200000
variable {F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

def entry77LegA (c : F) : Polynomial F :=
  let x := C c + X
  C (4/3:F) * (x^2-x+1)

def entry77LegB (c : F) : Polynomial F :=
  let x := C c + X
  C (4/27:F) * (x+1) * (2*x-1) * (x-2)

def entry77Flip {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1,0;0,-1]

theorem entry77LegDelta (c : F) :
    (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 = 16*c^2*(c-1)^2 := by
  simp [entry77LegA,entry77LegB]
  ring

theorem entry77LegDisc (c : F) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 ≠ 0 := by
  rw [entry77LegDelta]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (pow_ne_zero _ (sub_ne_zero.mpr hc1))

theorem entry77LegNumerators (c : F) :
    let x := C c + X
    let A := entry77LegA c
    let B := entry77LegB c
    let Δ := A^3 - 27*B^2
    3*(2*x*(x-1))*(-A^2*A.derivative + 18*B*B.derivative) = 4*Δ*(1-2*x) ∧
    (2*x*(x-1))*(-6*A*B.derivative + 9*A.derivative*B) = -(2*Δ) ∧
    3*A = 4*(x^2-x+1) := by
  dsimp only [entry77LegA,entry77LegB]
  refine ⟨?_,?_,?_⟩ <;> apply Polynomial.funext <;> intro t <;>
    simp [derivative_mul,derivative_pow] <;> ring

#print axioms entry77LegNumerators
end
end Q484.Katz
