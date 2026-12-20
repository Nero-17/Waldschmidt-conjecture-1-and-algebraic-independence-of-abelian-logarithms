import Mathlib
namespace Q484.Crystal
open Matrix
variable {L : Type} [Field L] [CharZero L]

/-- The rational quaternion 1 - conjugate(a) J carries the first
CM eigenspace to the required line. Its scalar multiple by the
adjugate is sufficient; no division or lifting of a whole algebra is used. -/
theorem exceptionQuadraticStabilizer (bar : L ≃+* L) (a t : L)
    (ht : t ≠ bar t) (hn : 1 + a * bar a ≠ 0) :
    let g : Matrix (Fin 2) (Fin 2) L := !![1, -(bar a); a, 1]
    let T : Matrix (Fin 2) (Fin 2) L := !![t,0;0,bar t]
    let U := g * T * g.adjugate
    g.det = 1 + a * bar a ∧ g *ᵥ ![1,0] = ![1,a] ∧
    U *ᵥ ![1,a] = ((1+a*bar a)*t) • ![1,a] ∧
    ¬ ∃ c : L, U = c • (1 : Matrix (Fin 2) (Fin 2) L) := by
  intro g T U
  have dg : g.det = 1 + a * bar a := by
    simp [g,Matrix.det_fin_two,mul_comm]
  have h₀ : g *ᵥ ![1,0] = ![1,a] := by
    ext i
    fin_cases i <;> simp [g,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  refine ⟨dg,h₀,?_,?_⟩
  · ext i
    fin_cases i <;> simp [U,g,T,Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,Matrix.mul_apply] <;> ring
  · rintro ⟨c,hc⟩
    have h : U * g = c • g := by rw [hc,smul_mul_assoc,one_mul]
    have h₁ := congrArg (fun m : Matrix (Fin 2) (Fin 2) L => m 0 0) h
    have h₂ := congrArg (fun m : Matrix (Fin 2) (Fin 2) L => m 1 1) h
    simp [U,g,T,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
    apply ht
    apply mul_left_cancel₀ hn
    first | linear_combination h₁ - h₂ | linear_combination h₂ - h₁

#print axioms exceptionQuadraticStabilizer
end Q484.Crystal
