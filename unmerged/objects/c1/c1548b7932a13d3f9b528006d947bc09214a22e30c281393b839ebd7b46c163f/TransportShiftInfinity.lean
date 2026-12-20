import Q484.CrystalFull.TransportInfinityClear

namespace Q484.Crystal
open HahnSeries WeierstrassCurve
variable {k U : Type*} [Field k] [Field U] [Algebra k U]
set_option maxHeartbeats 1800000

theorem transport_shift_infinity (W : WeierstrassCurve k)
    (f : U →ₐ[k] LaurentSeries k) (x y : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (eq : y^2 + algebraMap k U W.a₁*x*y + algebraMap k U W.a₃*y =
      x^3 + algebraMap k U W.a₂*x^2 + algebraMap k U W.a₄*x + algebraMap k U W.a₆)
    (e : U) (he : e ∈ Algebra.adjoin k ({x,y} : Set U)) (ne : e ≠ 0) (c : k) :
    let t := y - algebraMap k U c
    let R := Algebra.adjoin k ({x,y} : Set U)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set U)
    ∃ n : ℕ, e^3/t^n ∈ S ∧ (f (e^3/t^n)).order = 0 ∧
      (f (e^3/t^n)).coeff 0 ≠ 0 ∧
      ∀ z : U, e*z ∈ R → 0 ≤ (f z).order → e^3/t^n*z ∈ S := by
  intro t R S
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
  let A := Algebra.adjoin k ({x,t} : Set U)
  have sub : R ≤ A := by
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|h
    · exact Algebra.subset_adjoin (by simp)
    obtain rfl := Set.mem_singleton_iff.mp h
    have ht : t ∈ A := Algebra.subset_adjoin (by simp)
    change a ∈ A
    simpa only [t,sub_add_cancel] using A.add_mem ht (A.algebraMap_mem c)
  obtain ⟨n,h1,h2,h3,h4⟩ := transport_infinity_clear (v • W) f x t ox ot eq' e (sub he) ne
  exact ⟨n,h1,h2,h3,fun z hz => h4 z (sub hz)⟩

end Q484.Crystal

