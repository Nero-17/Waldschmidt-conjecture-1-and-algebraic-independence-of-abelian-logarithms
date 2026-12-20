import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Q484.Crystal

theorem localIntertwine23 {K H V : Type*} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V] (g : H ≃ₗ[K] V)
    (b : Module.Basis (Fin 2) K H) (c : Module.Basis (Fin 2) K V)
    (P : Module.End K H) (Q : Module.End K V) (h : ∀ z, g (P z) = Q (g z)) :
    LinearMap.toMatrix b b P =
      (LinearMap.toMatrix b c g.toLinearMap)⁻¹ * LinearMap.toMatrix c c Q *
        LinearMap.toMatrix b c g.toLinearMap := by
  have hi : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by
    ext x
    exact g.symm_apply_apply x
  have hinv : (LinearMap.toMatrix b c g.toLinearMap)⁻¹ =
      LinearMap.toMatrix c b g.symm.toLinearMap := by
    apply Matrix.inv_eq_left_inv
    rw [← LinearMap.toMatrix_comp, hi, LinearMap.toMatrix_id]
  have hp : (g.symm.toLinearMap.comp Q).comp g.toLinearMap = P := by
    ext x
    change g.symm (Q (g x)) = P x
    rw [← h, g.symm_apply_apply]
  rw [hinv, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, hp]

#print axioms localIntertwine23
end Q484.Crystal
