import Q484.Crystal.ExceptionNeroFirstPeriodPair
namespace Q484.Crystal.NeroFirstCopy
local notation "M₂" => Matrix (Fin 2) (Fin 2)

theorem firstBost {F H : Type} [Field F] [CharZero F] [AddCommGroup H]
    (σ : F →+* ℂ) (e' : ℂ × ℂ →+ H)
    (A : M₂ F) (B : M₂ ℚ) (R : M₂ ℤ)
    (Λ η Λ' η' : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ')
    (α : ℂ) (a : σ (A 0 0) = α) (b : A 0 1 = 0)
    (hΛ : ∀ x y : ℤ, α * Λ (x,y) =
      Λ' (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (target : ∀ z w, e' (z,w) = 0 ↔ ∃ v, Λ' v = z ∧ η' v = w)
    (per : ∀ v, e' (σ (A 0 0)*Λ v + σ (A 0 1)*η v,
        σ (A 1 0)*Λ v + σ (A 1 1)*η v) = 0)
    (m : ℕ) (hm : 0 < m) (scale : R.map (Int.castRingHom ℚ) = (m : ℚ) • B) :
    ((m : F)⁻¹ • A).map σ * !![Λ (1,0),Λ (0,1);η (1,0),η (0,1)] =
      !![Λ' (1,0),Λ' (0,1);η' (1,0),η' (0,1)] * B.map (Rat.castHom ℂ) := by
  let D : ℂ × ℂ →+ ℂ × ℂ :=
    { toFun := fun z => (σ (A 0 0)*z.1 + σ (A 0 1)*z.2,
                          σ (A 1 0)*z.1 + σ (A 1 1)*z.2)
      map_zero' := by simp
      map_add' := by intros; ext <;> simp <;> ring }
  have h := firstPeriodPair (e'.comp D) e' (AddMonoidHom.id H) (A.map σ) R
    Λ Λ' η η' inj α a (by simp [Matrix.map_apply,b]) hΛ per target (by intros; rfl)
  have ha : ((m : F)⁻¹ • A).map σ = (m : ℂ)⁻¹ • A.map σ := by
    ext i j
    simp [Matrix.map_apply]
  have hr : R.map (Int.castRingHom ℂ) = (m : ℂ) • B.map (Rat.castHom ℂ) := by
    ext i j
    have h' := congrArg (fun M : M₂ ℚ => (Rat.castHom ℂ) (M i j)) scale
    simpa [Matrix.map_apply] using h'
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [ha, Matrix.smul_mul, h, hr, Matrix.mul_smul, inv_smul_smul₀ hn]
#print axioms firstBost
end Q484.Crystal.NeroFirstCopy
