import Q484.CrystalFull.TransportGraphDouble
namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull HahnSeries
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 1800000


theorem transport_lift_infinity_regular {k U : Type*} [Field k] [Field U] [Algebra k U]
    (f : U →ₐ[k] LaurentSeries k) (x y : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (c : k) :
    let t := y - algebraMap k U c
    0 ≤ (f (x/t)).order ∧ 0 ≤ (f t⁻¹).order := by
  intro t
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

  have nt : f t ≠ 0 := by intro h; rw [h,order_zero] at ot; omega
  have nx : f x ≠ 0 := by intro h; rw [h,order_zero] at ox; omega
  have hi := order_mul nt (inv_ne_zero nt)
  rw [mul_inv_cancel₀ nt,order_one,ot] at hi
  rw [div_eq_mul_inv,map_mul,map_inv₀,order_mul nx (inv_ne_zero nt),ox]
  constructor <;> omega

theorem transport_lift_shift (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) (c : L)
    (hc : c ∉ Set.range (fun p : a.ker => (A.F p.val (traceGenericY E.toAffine)).coeff 0)) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) (d e t : R),
      tracePullEval A a pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField c ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
      (d:E.toAffine.FunctionField)*pull X ∈ R ∧ (d:E.toAffine.FunctionField)*pull Y ∈ R ∧
      (e:E.toAffine.FunctionField)*pull (X/(t:E.toAffine.FunctionField)) ∈ R ∧ (e:E.toAffine.FunctionField)*pull (t:E.toAffine.FunctionField)⁻¹ ∈ R ∧
      0 ≤ (A.F 0 (pull (X/(t:E.toAffine.FunctionField)))).order ∧ 0 ≤ (A.F 0 (pull (t:E.toAffine.FunctionField)⁻¹)).order := by
  intro X Y R
  haveI := finite_kernel_of_graph ga
  haveI : IsFractionRing R E.toAffine.FunctionField := trace_generic_fraction E.toAffine
  obtain ⟨pull,n,he,hn,ho⟩ := transport_graph_order E A a T ga
  let t : R := ⟨Y - algebraMap L E.toAffine.FunctionField c,
    R.sub_mem (Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c)⟩
  have inf := transport_lift_infinity_regular (A.F 0) X Y A.ox A.oy c
  obtain ⟨d,e,nd,ne,cp,dx,dy,ex,ey⟩ :=
    transport_shift_complement R A.F A.affine (pull X) (pull Y) (pull (X/(t:E.toAffine.FunctionField))) (pull (t:E.toAffine.FunctionField)⁻¹) t (by
      intro p
      simp only [ho]
      by_cases hp : a p = 0
      · right
        rw [hp]
        refine ⟨?_,mul_nonneg hn.le inf.1,mul_nonneg hn.le inf.2⟩
        change (A.F p (Y - algebraMap L E.toAffine.FunctionField c)).coeff 0 ≠ 0
        rw [map_sub,(A.F p).commutes,HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply,
          HahnSeries.C_apply,coeff_single_same]
        exact sub_ne_zero.mpr (fun h => hc ⟨⟨p,hp⟩,h⟩)
      · left
        generalize ha : a p = q at hp ⊢
        cases q with
        | zero => exact (hp rfl).elim
        | some x y h =>
          obtain ⟨hx,hy⟩ := A.expansion x y h
          exact ⟨mul_nonneg hn.le (trace_expansion_regular _ _ hx),
            mul_nonneg hn.le (trace_expansion_regular _ _ hy)⟩)
  refine ⟨pull,d,e,t,he,rfl,nd,ne,cp,dx,dy,ex,ey,?_⟩
  rw [ho,ho,map_zero]
  exact ⟨mul_nonneg hn.le inf.1,mul_nonneg hn.le inf.2⟩

end Q484.Crystal
