import Q484.Crystal.ExceptionNeroFirstQuotientAction
import Q484.MixedSlots.ThreeShiftPeriod

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

theorem firstPeriodScaledInput {I F L₀ : Type} [Field F] [Algebra F ℂ]
    [Field L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ]
    {Y : I → WeierstrassCurve.Affine F}
    {Z : I × Fin 4 → WeierstrassCurve.Affine F}
    (bet : ∀ i, CurveBetti (Y i) L₀) (out : ∀ l, CurveBetti (Z l) L₀)
    (vc : ∀ l : I × Fin 4, Point (((Y l.1).baseChange L₀).baseChange ℂ) →+
      Point (((Z l).baseChange L₀).baseChange ℂ))
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((bet l.1).exp z) =
      (out l).exp (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z)) :
    ∃ (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
      (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ),
      (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) ∧
      (∀ l : I × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
        (bet l.1).Λ (x,y) = (out l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) := by
  let c := fun l : I × Fin 4 => algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)
  have per (l : I × Fin 4) (z : ℤ × ℤ) : ∃ w, (out l).Λ w = c l * (bet l.1).Λ z := by
    apply ((out l).exactness _).mp
    have h : (bet l.1).exp ((bet l.1).Λ z) = 0 := ((bet l.1).exactness _).mpr ⟨z,rfl⟩
    exact (uniform l _).symm.trans (by rw [h,map_zero])
  choose a ha using fun l => per l (1,0)
  choose b hb using fun l => per l (0,1)
  let R := fun l => !![(a l).1,(b l).1;(a l).2,(b l).2]
  refine ⟨R,fun l => (firstQuotientScale l.2 : ℚ)⁻¹ • (R l).map (Int.castRingHom ℚ),?_,?_⟩
  · intro l
    have hn (j : Fin 4) : (firstQuotientScale j : ℚ) ≠ 0 := by
      fin_cases j <;> norm_num [firstQuotientScale]
    rw [smul_inv_smul₀ (hn l.2)]
  · intro l x y
    have hs : (x,y) = x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by ext <;> simp
    have ht : (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y) =
        x • a l + y • b l := by ext <;> simp [R,mul_comm]
    rw [ht,map_add,map_zsmul,map_zsmul,ha,hb,hs,map_add,map_zsmul,map_zsmul,
      mul_add,mul_smul_comm,mul_smul_comm]
    <;> rfl

#print axioms firstPeriodScaledInput
end Q484.Crystal.NeroFirstCopy
