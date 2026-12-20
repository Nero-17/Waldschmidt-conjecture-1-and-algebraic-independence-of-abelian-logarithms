import Q484.CrystalFull.TransportInfinityUnit
import Q484.CrystalFull.TransportShiftInfinity

namespace Q484.Crystal
open HahnSeries WeierstrassCurve
variable {k U : Type*} [Field k] [Field U] [Algebra k U]
set_option maxHeartbeats 1800000

theorem transport_graph_coprime (W : WeierstrassCurve k)
    (f : U →ₐ[k] LaurentSeries k) (x y : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k U W.a₁*x*y + algebraMap k U W.a₃*y =
      x^3 + algebraMap k U W.a₂*x^2 + algebraMap k U W.a₄*x + algebraMap k U W.a₆)
    (c : k) (b : U) (hn : (f b).coeff 0 ≠ 0) :
    let t := y - algebraMap k U c
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set U)
    t ≠ 0 ∧ ∀ hb : b ∈ S,
      IsCoprime (⟨t⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) (⟨b,hb⟩ : S) := by
  intro t S
  have ot : (f t).order = -3 := by
    have hz (i : ℤ) (hi : i < 0) : (f t).coeff i = (f y).coeff i := by
      unfold t
      rw [map_sub,f.commutes,HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply,
        HahnSeries.C_apply,coeff_single_of_ne hi.ne,sub_zero]
    have nc : (f t).coeff (-3) ≠ 0 := by
      rw [hz _ (by norm_num),← oy]
      exact coeff_order_eq_zero.not.mpr (by intro h; rw [h,order_zero] at oy; omega)
    refine le_antisymm (order_le_of_coeff_ne_zero nc)
      ((le_order_iff_forall (ne_zero_of_coeff_ne_zero nc)).mpr ?_)
    intro i hi
    rw [hz i (by omega),coeff_eq_zero_of_lt_order (by omega : i < (f y).order)]
  let v : VariableChange k := ⟨1,0,0,c⟩
  have eq' : t^2 + algebraMap k U (v • W).a₁*x*t + algebraMap k U (v • W).a₃*t =
      x^3 + algebraMap k U (v • W).a₂*x^2 + algebraMap k U (v • W).a₄*x +
        algebraMap k U (v • W).a₆ := by
    simp only [v,t,variableChange_def,inv_one,Units.val_one,map_sub,map_add,map_mul,
      map_one,map_zero,map_ofNat,map_pow]
    linear_combination eq
  have nf : f t ≠ 0 := by intro h; rw [h,order_zero] at ot; omega
  have nx : f x ≠ 0 := by intro h; rw [h,order_zero] at ox; omega
  have nt : t ≠ 0 := fun h => nf (by rw [h,map_zero])
  have hi := order_mul nf (inv_ne_zero nf)
  rw [mul_inv_cancel₀ nf,order_one,ot] at hi
  refine ⟨nt,fun hb => transport_infinity_unit f (x/t) t⁻¹ ?_ ?_ b hb hn ?_⟩
  · rw [div_eq_mul_inv,map_mul,map_inv₀,order_mul nx (inv_ne_zero nf),ox]
    omega
  · rw [map_inv₀]; omega
  · have h : (x/t)^3 / t⁻¹ = x^3/t^2 := by field_simp
    rw [h]
    exact transport_infinity_cubic x t nt S (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) (v • W) eq'

end Q484.Crystal
