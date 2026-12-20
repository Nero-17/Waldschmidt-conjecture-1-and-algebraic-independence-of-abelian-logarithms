import Mathlib
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite

/-- André I.5.3.2, p.56 supplies the crystalline action. With ordinary
composition of geometric maps the pullback is contravariant. -/
theorem firstCrystalRing {K D H : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] [AddCommGroup H] [Module K H]
    (b : Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective p) :
    ∃ ρ : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective ρ ∧
      ∀ d, ρ d = (LinearMap.toMatrix b b (p (op d))).transpose := by
  let R : D →+* Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun d => (LinearMap.toMatrix b b (p (op d))).transpose
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; simp
      map_mul' := by
        intro x y
        rw [op_mul,map_mul]
        change (LinearMap.toMatrix b b ((p (op y)).comp (p (op x)))).transpose = _
        rw [LinearMap.toMatrix_comp b b b, Matrix.transpose_mul] }
  refine ⟨R.toRatAlgHom, ?_, fun _ => rfl⟩
  intro x y h
  apply op_injective
  apply hp
  apply (LinearMap.toMatrix b b).injective
  exact Matrix.transpose_injective h

#print axioms firstCrystalRing
end Q484.Crystal.NeroFirstCopy
