import Q484.Crystal.ExceptionNormMateN6
import Q484.Crystal.ShearDegree

namespace Q484.Crystal
open MvPolynomial

set_option maxHeartbeats 650000 in
theorem exceptionNormProductN6 {I L : Type} [Fintype I] [Field L] [Infinite L]
    (P Q : MvPolynomial (I × Fin 2 × Fin 2) L)
    (hp : ∃ x : I → NeroSL L, eval (neroNormCoordinatesN6 x) P ≠ 0)
    (hq : ∃ x : I → NeroSL L, eval (neroNormCoordinatesN6 x) Q ≠ 0) :
    ∃ y : I → NeroSL L, eval (neroNormCoordinatesN6 y) P ≠ 0 ∧
      eval (neroNormCoordinatesN6 y) Q ≠ 0 := by
  classical
  choose S _ hS using fiveShears_degree L
  let U (t : I × Fin 2 × Fin 2) : MvPolynomial (I × Fin 5) L :=
    aeval (fun j => X (t.1,j)) (S t.2.1 t.2.2)
  let M (z : I × Fin 5 → L) (i : I) : NeroSL L :=
    ⟨fiveShears (fun j => z (i,j)), fiveShears_det _⟩
  have ev (z : I × Fin 5 → L) (R : MvPolynomial (I × Fin 2 × Fin 2) L) :
      eval z (aeval U R) = eval (neroNormCoordinatesN6 (M z)) R := by
    have h : (aeval z : MvPolynomial (I × Fin 5) L →ₐ[L] L).comp (aeval U) =
        aeval (neroNormCoordinatesN6 (M z)) := by
      ext t
      simp only [AlgHom.comp_apply, aeval_X]
      have hc : (aeval z : MvPolynomial (I × Fin 5) L →ₐ[L] L).comp
          (aeval (fun j : Fin 5 => X (t.1,j))) = aeval (fun j => z (t.1,j)) := by
        ext j
        simp
      exact (DFunLike.congr_fun hc (S t.2.1 t.2.2)).trans (hS _ _ _)
    exact DFunLike.congr_fun h R
  have nz (R : MvPolynomial (I × Fin 2 × Fin 2) L)
      (hr : ∃ x : I → NeroSL L, eval (neroNormCoordinatesN6 x) R ≠ 0) :
      aeval U R ≠ 0 := by
    obtain ⟨x,hx⟩ := hr
    choose z hz using fun i => fiveShears_surj (x i).val (x i).property
    have hm : M (fun t => z t.1 t.2) = x := funext fun i => Subtype.ext (hz i)
    intro he
    have h := ev (fun t => z t.1 t.2) R
    rw [he,map_zero,hm] at h
    exact hx h.symm
  by_contra! hn
  apply mul_ne_zero (nz P hp) (nz Q hq)
  apply MvPolynomial.funext
  intro z
  rw [map_mul, ev, ev, map_zero]
  by_cases h : eval (neroNormCoordinatesN6 (M z)) P = 0
  · rw [h, zero_mul]
  · rw [hn (M z) h, mul_zero]

#print axioms exceptionNormProductN6
end Q484.Crystal
