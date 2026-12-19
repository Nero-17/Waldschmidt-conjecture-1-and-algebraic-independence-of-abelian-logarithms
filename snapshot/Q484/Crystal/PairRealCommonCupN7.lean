import Q484.Crystal.PairRealTraceN7

namespace Q484.JointCrystal
open Module

variable {K H C : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup C] [Module K C]

theorem pairRealCupValuesN7 (b : Basis (Fin 2) K H)
    (e : H ≃ₗ[K] C) (cup : C →ₗ[K] C →ₗ[K] K)
    (alt : ∀ x, cup x x = 0) (x y : H) :
    cup (e x) (e y) = pairRealAreaN7 b x y * cup (e (b 0)) (e (b 1)) := by
  have flip : cup (e (b 1)) (e (b 0)) = -cup (e (b 0)) (e (b 1)) := by
    have h := alt (e (b 0) + e (b 1))
    simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
    linear_combination h
  have expand (v : H) : e v = b.coord 0 v • e (b 0) + b.coord 1 v • e (b 1) := by
    have h := congrArg e (b.sum_repr v)
    rw [Fin.sum_univ_two,map_add,map_smul,map_smul] at h
    exact h.symm
  change cup (e x) (e y) =
    (b.coord 0 x * b.coord 1 y - b.coord 1 x * b.coord 0 y) * _
  rw [expand x,expand y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt,flip]
  ring

theorem pairRealCommonCupN7 {α : Type}
    {Z : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    (w : ∀ i, Basis (Fin 2) K (Z i)) (t : Fin 2 → α)
    (refBasis : Basis (Fin 2) K H) (a₀ : Module.Dual K C ≃ₗ[K] H)
    (comparison : ∀ r, C ≃ₗ[K] Z (t r))
    (crysCup : Module.Dual K C →ₗ[K] Module.Dual K C →ₗ[K] K)
    (alt : ∀ x, crysCup x x = 0)
    (nz : crysCup (a₀.symm (refBasis 0)) (a₀.symm (refBasis 1)) ≠ 0)
    (same : ∀ r, crysCup ((comparison r).dualMap ((w (t r)).dualBasis 0))
      ((comparison r).dualMap ((w (t r)).dualBasis 1)) =
      crysCup (a₀.symm (refBasis 0)) (a₀.symm (refBasis 1))) :
    ∃ μ : K, μ ≠ 0 ∧
      (∀ x y, pairRealAreaN7 refBasis (a₀ x) (a₀ y) = μ * crysCup x y) ∧
      (∀ r x y, pairRealAreaN7 (w (t r)).dualBasis x y =
        μ * crysCup ((comparison r).dualMap x) ((comparison r).dualMap y)) := by
  refine ⟨_,inv_ne_zero nz,?_,?_⟩
  · intro x y
    have h := pairRealCupValuesN7 refBasis a₀.symm crysCup alt (a₀ x) (a₀ y)
    rw [a₀.symm_apply_apply,a₀.symm_apply_apply] at h
    rw [h,mul_left_comm,inv_mul_cancel₀ nz,mul_one]
  · intro r x y
    rw [pairRealCupValuesN7 (w (t r)).dualBasis (comparison r).dualMap crysCup alt x y,
      same r,mul_left_comm,inv_mul_cancel₀ nz,mul_one]

#print axioms pairRealCommonCupN7
end Q484.JointCrystal
