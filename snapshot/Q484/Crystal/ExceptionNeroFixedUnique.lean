import Q484.Crystal.ExceptionNeroFirstPeriodScaledInput

namespace Q484.Crystal.NeroFirstCopy

theorem fixedUniqueInj (Λ : ℤ × ℤ →+ ℂ)
    (h : LinearIndependent ℝ ![Λ (1,0),Λ (0,1)]) :
    Function.Injective Λ := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  have hz : Λ (x-u,y-v) = 0 := by
    change Λ ((x,y) - (u,v)) = 0
    rw [map_sub, he, sub_self]
  have hs : (x-u,y-v) = (x-u) • ((1,0) : ℤ × ℤ) + (y-v) • ((0,1) : ℤ × ℤ) := by
    ext <;> simp
  rw [hs,map_add,map_zsmul,map_zsmul] at hz
  have hc := Fintype.linearIndependent_iff.mp h
    ![((x-u : ℤ) : ℝ), ((y-v : ℤ) : ℝ)] (by
      rw [Fin.sum_univ_two]
      change ((x-u : ℤ) : ℝ) • Λ (1,0) + ((y-v : ℤ) : ℝ) • Λ (0,1) = 0
      simpa only [Int.cast_smul_eq_zsmul] using hz)
  have hx : ((x-u : ℤ) : ℝ) = 0 := hc 0
  have hy : ((y-v : ℤ) : ℝ) = 0 := hc 1
  exact Prod.ext (sub_eq_zero.mp (by exact_mod_cast hx))
    (sub_eq_zero.mp (by exact_mod_cast hy))

theorem fixedUniqueWindows {I : Type}
    (Λ : I × Fin 4 → ℤ × ℤ → ℂ)
    (inj : ∀ l, Function.Injective (Λ l))
    (src : I × Fin 4 → ℤ → ℤ → ℂ)
    (W : (I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) → Prop)
    (R₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (B₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (sc₀ : ∀ l, (R₀ l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B₀ l)
    (per₀ : ∀ l, ∀ x y : ℤ, src l x y =
      Λ l (R₀ l 0 0*x + R₀ l 0 1*y,R₀ l 1 0*x + R₀ l 1 1*y))
    (once : W B₀)
    (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (sc : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l)
    (per : ∀ l, ∀ x y : ℤ, src l x y =
      Λ l (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) : W B := by
  have hr : R = R₀ := by
    funext l
    have h₀ := inj l ((per l 1 0).symm.trans (per₀ l 1 0))
    have h₁ := inj l ((per l 0 1).symm.trans (per₀ l 0 1))
    simp only [mul_one,mul_zero,add_zero,zero_add,Prod.mk.injEq] at h₀ h₁
    ext i j
    fin_cases i <;> fin_cases j
    · exact h₀.1
    · exact h₁.1
    · exact h₀.2
    · exact h₁.2
  subst R
  have hb : B = B₀ := by
    funext l
    have hn (j : Fin 4) : (firstQuotientScale j : ℚ) ≠ 0 := by
      fin_cases j <;> norm_num [firstQuotientScale]
    have he := (sc l).symm.trans (sc₀ l)
    simpa only [inv_smul_smul₀ (hn l.2)] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => (firstQuotientScale l.2 : ℚ)⁻¹ • M) he
  exact hb.symm ▸ once

#print axioms fixedUniqueInj
#print axioms fixedUniqueWindows
end Q484.Crystal.NeroFirstCopy
