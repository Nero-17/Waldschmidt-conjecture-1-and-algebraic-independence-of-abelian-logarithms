import Q484.Crystal.ExceptionNeroGridReal

namespace Q484.Crystal
noncomputable section
variable {I : Type} {n : ℕ} (port : Fin n → I)
    (φ : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] ℂ)

def neroGridMate : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] ℂ where
  toFun x := star (φ (neroGridAction port (fun _ => neroGridJ) (fun r => star (x r))))
  map_add' x y := by
    have add : (fun r => star ((x + y) r)) =
        (fun r => star (x r)) + (fun r => star (y r)) := by
      funext r
      simp
    rw [add, map_add, map_add, star_add]
  map_smul' c x := by
    have sm : (fun r => star ((c • x) r)) = star c • (fun r => star (x r)) := by
      funext r
      simp [mul_comm]
    rw [sm, map_smul, map_smul]
    simp [mul_comm]

theorem exceptionNeroGridMate (g : I → NeroSL ℂ) (x : (Fin n → Fin 2) → ℂ) :
    neroGridMate port φ (neroGridAction port g x) =
      star (φ (neroGridAction port (neroGridMul (fun _ => neroGridJ) (neroGridConj g))
        (fun r => star (x r)))) := by
  have hc : (fun r => star (neroGridAction port g x r)) =
      neroGridAction port (neroGridConj g) (fun r => star (x r)) := by
    have inv : neroGridConj (neroGridConj g) = g := by
      funext i
      apply Subtype.ext
      ext r s
      exact star_star _
    simpa only [inv] using exceptionNeroGridConj port (neroGridConj g) x
  change star (φ (neroGridAction port (fun _ => neroGridJ)
    (fun r => star (neroGridAction port g x r)))) = _
  rw [hc, exceptionNeroGridAction]

theorem exceptionNeroGridJSquare (hn : Even n) (x : (Fin n → Fin 2) → ℂ) :
    neroGridAction port (fun _ => neroGridJ)
      (neroGridAction port (fun _ => neroGridJ) x) = x := by
  classical
  let J : I → NeroSL ℂ := fun _ => neroGridJ
  have h (i : I) : (neroGridMul J J i).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [neroGridMul,J,neroGridJ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have m : neroGridMatrix port (neroGridMul J J) = 1 := by
    ext a b
    rw [neroGridMatrix_apply, Matrix.one_apply]
    by_cases he : a = b
    · subst b
      simp [h,hn.neg_one_pow]
    · rw [if_neg he]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h,Matrix.one_apply,hj])
  rw [exceptionNeroGridAction]
  change (neroGridMatrix port (neroGridMul J J)).mulVec x = x
  rw [m, Matrix.one_mulVec]

theorem exceptionNeroGridMateFixed (hn : Even n) (δ : ℂ) (hδ : star δ = -δ) :
    (∀ r, star ((φ + neroGridMate port φ)
        (neroGridAction port (fun _ => neroGridJ) (Pi.single r 1))) =
        (φ + neroGridMate port φ) (Pi.single r 1)) ∧
    (∀ r, star ((δ • (φ - neroGridMate port φ))
        (neroGridAction port (fun _ => neroGridJ) (Pi.single r 1))) =
        (δ • (φ - neroGridMate port φ)) (Pi.single r 1)) := by
  let J : I → NeroSL ℂ := fun _ => neroGridJ
  have cj : neroGridConj J = J := by
    funext i
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;> simp [neroGridConj,J,neroGridJ]
  have e (r : Fin n → Fin 2) :
      (fun i => star ((Pi.single r 1 : (Fin n → Fin 2) → ℂ) i)) = Pi.single r 1 := by
    funext i
    simp [Pi.single_apply]
  have left (r : Fin n → Fin 2) :
      star (φ (neroGridAction port J (Pi.single r 1))) = neroGridMate port φ (Pi.single r 1) := by
    change _ = star (φ (neroGridAction port J
      (fun i => star ((Pi.single r 1 : (Fin n → Fin 2) → ℂ) i))))
    rw [e]
  have right (r : Fin n → Fin 2) :
      star (neroGridMate port φ (neroGridAction port J (Pi.single r 1))) = φ (Pi.single r 1) := by
    rw [exceptionNeroGridMate, cj, e, star_star, ← exceptionNeroGridAction]
    exact congrArg φ (exceptionNeroGridJSquare port hn (Pi.single r 1))
  constructor
  · intro r
    simp only [LinearMap.add_apply, star_add]
    exact (congrArg₂ (· + ·) (left r) (right r)).trans (add_comm _ _)
  · intro r
    change star (δ * (φ (neroGridAction port J (Pi.single r 1)) -
      neroGridMate port φ (neroGridAction port J (Pi.single r 1)))) =
      δ * (φ (Pi.single r 1) - neroGridMate port φ (Pi.single r 1))
    rw [star_mul, star_sub, left, right, hδ]
    ring

#print axioms exceptionNeroGridMate
#print axioms exceptionNeroGridMateFixed
end
end Q484.Crystal
