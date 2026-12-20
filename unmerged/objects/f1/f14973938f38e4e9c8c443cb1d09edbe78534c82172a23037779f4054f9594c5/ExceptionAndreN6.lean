import Q484.Crystal.ExceptionAndreFamily

namespace Q484.Crystal
open Q484.JointCrystal Module
variable {K E H κ : Type} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]

theorem exceptionAndreN6 (k : Type) [Field k] [CharZero k] [Algebra k K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
    (w : Basis (Fin 2) K E) (b : Basis (Fin 2) K H)
    (e : E ≃ₗ[K] H) (u : κ → Module.End K H)
    (ha : ∀ d a c, LinearMap.toMatrix b b (u d) a c ∈ Set.range (algebraMap k K))
    (hi : b.dualBasis 0 (e (w 0)) = 0 ∨
      b.dualBasis 1 (e (w 0)) / b.dualBasis 0 (e (w 0)) ∈ Set.range (algebraMap k K)) :
    Algebra.trdeg k (cmOperatorField k (fun d =>
      LinearMap.toMatrix w w (e.symm.toLinearMap.comp ((u d).comp e.toLinearMap)))) ≤ 2 := by
  let B := LinearMap.toMatrix w b e.toLinearMap
  let U := fun d => LinearMap.toMatrix b b (u d)
  let N := fun d => LinearMap.toMatrix w w (e.symm.toLinearMap.comp ((u d).comp e.toLinearMap))
  have hd : B.det ≠ 0 := by
    have h : B * LinearMap.toMatrix b w e.symm.toLinearMap = 1 := by
      unfold B
      rw [← LinearMap.toMatrix_comp]
      simp
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h'
    exact left_ne_zero_of_mul_eq_one h'
  have he (d : κ) : B * N d = U d * B := by
    unfold B N U
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    apply congrArg (LinearMap.toMatrix w b)
    ext z
    exact e.apply_symm_apply _
  exact (cmOperatorUpper k B hd U N ha he).2 ((exceptionAndreColumn k w b e).mpr hi)

#print axioms exceptionAndreN6
end Q484.Crystal
