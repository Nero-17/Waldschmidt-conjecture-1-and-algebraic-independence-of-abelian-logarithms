import Q484.Crystal.ExceptionNeroFirstBost
namespace Q484.Crystal.NeroFirstCopy
local notation "M₂" => Matrix (Fin 2) (Fin 2)

theorem firstBostLie {F G H V W : Type} [Field F] [CharZero F]
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (σ : F →+* ℂ)
    (exp : V →+ G) (exp' : W →+ H) (df : V →ₗ[ℂ] W)
    (src : V ≃ₗ[ℂ] (ℂ × ℂ)) (dst : W ≃ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ z, exp z = 0 → exp' (df z) = 0)
    (A : M₂ F) (B : M₂ ℚ) (R : M₂ ℤ) (m : ℕ) (hm : 0 < m)
    (scale : R.map (Int.castRingHom ℚ) = (m : ℚ) • B)
    (col₀ : dst (df (src.symm (1,0))) = (σ ((m : F)*A 0 0),σ ((m : F)*A 1 0)))
    (col₁ : dst (df (src.symm (0,1))) = (0,σ ((m : F)*A 1 1)))
    (b : A 0 1 = 0)
    (Λ η Λ' η' : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ')
    (hΛ : ∀ x y : ℤ, σ ((m : F)*A 0 0) * Λ (x,y) =
      Λ' (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (source : ∀ v, exp (src.symm (Λ v,η v)) = 0)
    (target : ∀ z w, exp' (dst.symm (z,w)) = 0 ↔ ∃ v, Λ' v = z ∧ η' v = w) :
    A.map σ * !![Λ (1,0),Λ (0,1);η (1,0),η (0,1)] =
      !![Λ' (1,0),Λ' (0,1);η' (1,0),η' (0,1)] * B.map (Rat.castHom ℂ) := by
  have hn : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have h := firstBost σ (exp'.comp dst.symm.toLinearMap.toAddMonoidHom)
    ((m : F) • A) B R Λ η Λ' η' inj _ rfl (by simp [b]) hΛ target
  suffices p : ∀ v, exp' (dst.symm (σ ((m : F)*A 0 0)*Λ v + σ ((m : F)*A 0 1)*η v,
         σ ((m : F)*A 1 0)*Λ v + σ ((m : F)*A 1 1)*η v)) = 0 by
    simpa only [inv_smul_smul₀ hn] using h p m hm scale
  intro v
  have e : (Λ v, η v) = Λ v • ((1,0) : ℂ × ℂ) + η v • ((0,1) : ℂ × ℂ) := by
    ext <;> simp
  have he : dst (df (src.symm (Λ v,η v))) =
      (σ ((m : F)*A 0 0)*Λ v + σ ((m : F)*A 0 1)*η v,
       σ ((m : F)*A 1 0)*Λ v + σ ((m : F)*A 1 1)*η v) := by
    rw [e,map_add,map_smul,map_smul,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
      col₀,col₁]
    ext <;> simp [b,mul_comm]
  rw [← he, LinearEquiv.symm_apply_apply]
  exact per _ (source v)
#print axioms firstBostLie
end Q484.Crystal.NeroFirstCopy
