import Q484.CrystalFull.LegendreShiftDet

namespace Q484.Katz
open Q484.Crystal
variable {R K : Type*} [CommRing R] [CommRing K]

theorem entry77_solution_system (D : R →+ R) (t u v : R)
    (hu : D (D u) = -(t * (t - 1)) * u)
    (hv : D (D v) = -(t * (t - 1)) * v) :
    (!![u,v;D u,D v] : Matrix (Fin 2) (Fin 2) R).map D =
      !![0,1;-(t * (t - 1)),0] * !![u,v;D u,D v] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hu,hv]

theorem entry77_solution_initial (D : R →+ R) (center : R →+* K) (e : K) (u v : R) :
    (!![u,v;D u,D v] : Matrix (Fin 2) (Fin 2) R).map center = !![1,0;e,1] ↔
    center u = 1 ∧ center v = 0 ∧ center (D u) = e ∧ center (D v) = 1 := by
  constructor
  · intro h
    exact ⟨congrArg (fun M => M 0 0) h,congrArg (fun M => M 0 1) h,
      congrArg (fun M => M 1 0) h,congrArg (fun M => M 1 1) h⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃,h₄]

theorem entry77_solution_extract (D : R →+ R) (center endpoint : R →+* K)
    (t : R) (e : K) (H : Matrix (Fin 2) (Fin 2) R)
    (system : H.map D = !![0,1;-(t * (t - 1)),0] * H)
    (init : H.map center = !![1,0;e,1]) :
    ∃ u v : R, D (D u) = -(t * (t - 1)) * u ∧ D (D v) = -(t * (t - 1)) * v ∧
      center u = 1 ∧ center v = 0 ∧ center (D u) = e ∧ center (D v) = 1 ∧
      H.map endpoint = !![endpoint u,endpoint v;endpoint (D u),endpoint (D v)] := by
  have top (j : Fin 2) : D (H 0 j) = H 1 j := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M => M 0 j) system
  have bottom (j : Fin 2) : D (D (H 0 j)) = -(t * (t - 1)) * H 0 j := by
    rw [top]
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M => M 1 j) system
  refine ⟨H 0 0,H 0 1,bottom 0,bottom 1,?_,?_,?_,?_,?_⟩
  · exact congrArg (fun M => M 0 0) init
  · exact congrArg (fun M => M 0 1) init
  · rw [top]
    exact congrArg (fun M => M 1 0) init
  · rw [top]
    exact congrArg (fun M => M 1 1) init
  · rw [top,top]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem entry77_solution_initial_shift {A : Type*} [Field A] [CharZero A]
    (D : R →+ R) (center : R →+* A) (e : A) (u v : R) :
    (!![u,v;D u,D v] : Matrix (Fin 2) (Fin 2) R).map center = legendreShiftC e ↔
    center u = 1 ∧ center v = 0 ∧ center (D u) = e ∧ center (D v) = 1 :=
  entry77_solution_initial D center e u v

#print axioms entry77_solution_system
#print axioms entry77_solution_extract
#print axioms entry77_solution_initial_shift
end Q484.Katz
