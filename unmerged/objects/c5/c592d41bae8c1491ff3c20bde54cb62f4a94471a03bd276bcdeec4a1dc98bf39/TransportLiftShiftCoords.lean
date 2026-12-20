import Q484.CrystalFull.TransportAtOriginResult
import Q484.CrystalFull.TransportVerticalModel
namespace Q484.Crystal
open HahnSeries WeierstrassCurve
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true
private theorem transport_shift_coordinates {k U : Type*} [Field k] [Field U] [Algebra k U]
    (W : WeierstrassCurve k) (f : U →ₐ[k] LaurentSeries k) (x y : U) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k U W.a₁*x*y + algebraMap k U W.a₃*y =
      x^3 + algebraMap k U W.a₂*x^2 + algebraMap k U W.a₄*x + algebraMap k U W.a₆)
    (c : k) :
    let t := y - algebraMap k U c
    let V := transportVertical c • W
    (f t).order = -3 ∧ t ≠ 0 ∧
    t^2 + algebraMap k U V.a₁*x*t + algebraMap k U V.a₃*t =
      x^3 + algebraMap k U V.a₂*x^2 + algebraMap k U V.a₄*x + algebraMap k U V.a₆ := by
  intro t V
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
  exact ⟨ot,fun h => nf (by rw [h,map_zero]),eq'⟩

theorem transport_shift_laurent {k : Type*} [Field k] (D : WeierstrassCurve k)
    [D.IsElliptic] (c : k) :
    let U := D.toAffine.FunctionField
    let x := traceGenericX D.toAffine
    let y := traceGenericY D.toAffine - algebraMap k U c
    let V := transportVertical c • D
    ∃ f : U →ₐ[k] LaurentSeries k, (f x).order = -2 ∧ (f y).order = -3 ∧ y ≠ 0 ∧
    y^2 + algebraMap k U V.a₁*x*y + algebraMap k U V.a₃*y =
      x^3 + algebraMap k U V.a₂*x^2 + algebraMap k U V.a₄*x + algebraMap k U V.a₆ := by
  classical
  intro U x y V
  obtain ⟨u,w,ou,ow,eq,_⟩ := Q484.Signed.sigma_laurent_long D.toAffine
  obtain ⟨f,fu,fw⟩ := trace_generic_embedding D.toAffine u w
    (trace_transcendental (AlgHom.id k (LaurentSeries k)) u ou) eq
  refine ⟨f,by unfold x; rw [fu,ou],?_⟩
  apply transport_shift_coordinates D f (traceGenericX D.toAffine) (traceGenericY D.toAffine) (by rw [fw,ow]) _ c
  apply (show Function.Injective f from f.injective)
  simp only [map_add,map_mul,map_pow,fu,fw,AlgHom.commutes]
  exact eq

theorem transport_shift_generic {F : Type} [Field F] (O : ValuationSubring F)
    (H : WeierstrassCurve O) (E : WeierstrassCurve F) [E.IsElliptic]
    (gen : H.map (algebraMap O F) = E) (c : O)
    (w : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) :
    let M := E.toAffine.FunctionField
    letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap F M (algebraMap O F c)
    let T := transportVertical c • H
    y ≠ 0 ∧ w y ≠ 0 ∧ x ^ 3 = y ^ 2 + algebraMap (↥O) M T.a₁ * x * y + algebraMap (↥O) M T.a₃ * y -
      algebraMap (↥O) M T.a₂ * x ^ 2 - algebraMap (↥O) M T.a₄ * x - algebraMap (↥O) M T.a₆ := by
  intro M x y T
  obtain ⟨_,_,_,hy,eq⟩ := transport_shift_laurent E (algebraMap O F c)
  refine ⟨hy,fun hz => hy (w.injective (hz.trans (map_zero w).symm)),?_⟩
  have ht : transportVertical (algebraMap O F c) • E = T.map (algebraMap O F) := by
    unfold T
    rw [transport_vertical_curve,gen]
  rw [ht] at eq
  change y^2 + algebraMap F M (algebraMap O F T.a₁)*x*y + algebraMap F M (algebraMap O F T.a₃)*y =
    x^3 + algebraMap F M (algebraMap O F T.a₂)*x^2 + algebraMap F M (algebraMap O F T.a₄)*x +
      algebraMap F M (algebraMap O F T.a₆) at eq
  exact (show x^3 = y^2 + algebraMap F M (algebraMap O F T.a₁) * x * y +
      algebraMap F M (algebraMap O F T.a₃) * y - algebraMap F M (algebraMap O F T.a₂) * x^2 -
      algebraMap F M (algebraMap O F T.a₄) * x - algebraMap F M (algebraMap O F T.a₆) from by
    rw [eq]
    ring)
#print axioms transport_shift_laurent
#print axioms transport_shift_generic
end Q484.Crystal
