import Q484.Crystal.ExceptionNeroRealizationSource

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
open scoped Classical
variable {I J : Type} {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

theorem sourcePhysical_one {F : Type} [Field F] :
    physical w first (fun _ => (1 : Matrix (Fin 2) (Fin 2) F)) e = 1 := by
  ext r s
  obtain ⟨r,rfl⟩ := e.surjective r
  obtain ⟨s,rfl⟩ := e.surjective s
  simp only [physical, Matrix.of_apply, e.symm_apply_apply, Matrix.one_apply, e.apply_eq_iff_eq]
  rcases r with u | ⟨l,a⟩ <;> rcases s with v | ⟨m,b⟩
  · cases u
    cases v
    simp [block]
  · simp [block]
  · simp [block]
  · by_cases h : l = m
    · subst m
      simp [block, Matrix.one_apply]
    · simp [block, h]

theorem sourceT_det (hB : ∀ l, (B l).det ≠ 0) : (sourceT w first e B).det ≠ 0 := by
  let τ := Rat.castHom ℂ
  have up : upperShear (0 : ℂ) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [upperShear, Matrix.one_apply]
  have lo : lowerShear (0 : ℂ) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lowerShear, Matrix.one_apply]
  have hG : (fun l : I × Fin 4 => (B l).map τ * fiveShears (fun _ => (0 : ℂ)) *
      ((B l)⁻¹).map τ) = fun _ => 1 := by
    funext l
    simp only [fiveShears, up, lo, mul_one]
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB l)),
      Matrix.map_one] <;> simp
  have he := sourceT_eval w first e B τ (fun _ => 0)
  rw [hG, sourcePhysical_one] at he
  intro hz
  have H := (eval₂Hom τ (fun _ : I × Fin 5 => 0)).map_det (sourceT w first e B)
  rw [hz, map_zero] at H
  change (0 : ℂ) = ((sourceT w first e B).map (eval₂Hom τ (fun _ : I × Fin 5 => 0))).det at H
  rw [he, Matrix.det_one] at H
  exact zero_ne_one H

end Q484.Crystal.NeroFirstCopy


