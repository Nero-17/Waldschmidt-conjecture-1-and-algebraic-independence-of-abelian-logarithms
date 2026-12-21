import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
namespace Q484.Crystal.NeroFirstCopy
open Module
theorem firstCMScaleBasisN7 {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (basisMap : (K × K) ≃ₗ[K] H) (π : K) (hπ : π ≠ 0) :
    ∃ b : Basis (Fin 2) K H, b 0 = π⁻¹ • basisMap (1,0) ∧
      b 1 = π⁻¹ • basisMap (1,0) + π • basisMap (0,1) := by
  let g : (Fin 2 → K) ≃ₗ[K] (K × K) :=
    { toFun := fun x => (π⁻¹ * (x 0 + x 1), π * x 1)
      invFun := fun y => ![π * y.1 - π⁻¹ * y.2, π⁻¹ * y.2]
      left_inv := by
        intro x
        funext i
        fin_cases i <;> simp [hπ,mul_inv_cancel_left₀,inv_mul_cancel_left₀]
      right_inv := by
        intro y
        apply Prod.ext <;> simp [hπ,mul_inv_cancel_left₀,inv_mul_cancel_left₀]
      map_add' := by intro x y; apply Prod.ext <;> simp <;> ring
      map_smul' := by intro c x; apply Prod.ext <;> simp <;> ring }
  refine ⟨(Pi.basisFun K (Fin 2)).map (g.trans basisMap), ?_, ?_⟩
  · rw [Module.Basis.map_apply, LinearEquiv.trans_apply, ← map_smul]
    apply congrArg basisMap
    apply Prod.ext <;> simp [g, Pi.basisFun_apply, Pi.single_apply]
  · rw [Module.Basis.map_apply, LinearEquiv.trans_apply, ← map_smul, ← map_smul, ← map_add]
    apply congrArg basisMap
    apply Prod.ext <;> simp [g, Pi.basisFun_apply, Pi.single_apply]
#print axioms firstCMScaleBasisN7
end Q484.Crystal.NeroFirstCopy