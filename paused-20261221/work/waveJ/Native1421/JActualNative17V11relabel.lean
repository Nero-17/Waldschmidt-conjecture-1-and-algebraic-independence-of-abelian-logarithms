import Mathlib
namespace Q484.Native1421
variable {N : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod N) M]

noncomputable def divisionRelabel (δ : M) :
    (ZMod N × M) ≃ₗ[ZMod N] (ZMod N × M) where
  toFun z := (z.1, z.2 + z.1 • δ)
  invFun z := (z.1, z.2 + z.1 • (-δ))
  left_inv := by
    rintro ⟨a,T⟩
    simp [smul_neg]
  right_inv := by
    rintro ⟨a,T⟩
    simp [smul_neg]
  map_add' := by
    rintro ⟨a,T⟩ ⟨b,U⟩
    apply Prod.ext
    · rfl
    · change T + U + (a+b) • δ = (T+a • δ) + (U+b • δ)
      rw [add_smul]
      abel
  map_smul' := by
    intro c z
    apply Prod.ext
    · rfl
    · change c • z.2 + (c * z.1) • δ = c • (z.2 + z.1 • δ)
      rw [smul_add,mul_smul]

theorem divisionRelabel_zero_row (δ T : M) :
    divisionRelabel δ ((0 : ZMod N), T) = (0, T) := by
  change ((0 : ZMod N), T + (0 : ZMod N) • δ) = (0,T)
  rw [zero_smul,add_zero]

theorem divisionRelabel_point (δ q : M) (a : ZMod N) (T : M) :
    a • (q - δ) + (divisionRelabel δ (a, T)).2 = a • q + T := by
  change a • (q - δ) + (T + a • δ) = a • q + T
  rw [smul_sub]
  abel

theorem divisionRelabel_ambient_point {A : Type*} [AddCommGroup A]
    (ι : M →+ A) (δ : M) (q : A) (m : ℤ) (T : M) :
    m • (q - ι δ) + ι (divisionRelabel δ ((m : ZMod N), T)).2 = m • q + ι T := by
  change m • (q - ι δ) + ι (T + (m : ZMod N) • δ) = m • q + ι T
  rw [map_add, Int.cast_smul_eq_zsmul, map_zsmul, smul_sub]
  abel

theorem divisionRelabel_composite {W : Type*} [AddCommGroup W] [Module (ZMod N) W]
    (δ : M) (grid : W →ₗ[ZMod N] (ZMod N × M)) :
    ∃ newGrid : W →ₗ[ZMod N] (ZMod N × M),
      ∀ z, newGrid z = ((grid z).1, (grid z).2 + (grid z).1 • δ) := by
  exact ⟨(divisionRelabel δ).toLinearMap.comp grid,fun _ => rfl⟩

#print axioms divisionRelabel_ambient_point
#print axioms divisionRelabel_composite
end Q484.Native1421
