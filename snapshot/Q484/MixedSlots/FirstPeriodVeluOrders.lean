import Q484.MixedSlots.FirstPeriodVeluPull
import Q484.Crystal.TraceChartPullback
import Q484.Crystal.TraceRegular

namespace Q484.MixedSlots
open Q484.Crystal HahnSeries WeierstrassCurve.Affine

variable {L H : Type*} [Field L] [DecidableEq L] [Fintype H] [Zero H]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

private theorem veluKeepPole (x r : LaurentSeries L) (hx : x.order < 0)
    (hr : 0 ≤ r.order) : (x+r).order = x.order := by
  by_cases h : r = 0
  · rw [h,add_zero]
  have hn : x ≠ 0 := by intro e; rw [e,order_zero] at hx; omega
  have lt := lt_of_lt_of_le hx hr
  have nz : (x+r).coeff x.order ≠ 0 := by
    rw [coeff_add,coeff_eq_zero_of_lt_order lt,add_zero]
    intro hz
    have impossible : x.order + 1 ≤ x.order := by
      apply (le_order_iff_forall hn).mpr
      intro i hi
      by_cases eq : i = x.order
      · rw [eq,hz]
      exact coeff_eq_zero_of_lt_order (by omega)
    omega
  refine le_antisymm (order_le_of_coeff_ne_zero nz)
    ((le_order_iff_forall (ne_zero_of_coeff_ne_zero nz)).mpr ?_)
  intro i hi
  rw [coeff_add,coeff_eq_zero_of_lt_order hi,coeff_eq_zero_of_lt_order (hi.trans lt),add_zero]

set_option maxHeartbeats 1600000 in
theorem firstPeriodVeluOrders (A : TraceAtlas V) (shift : H → V.Point)
    (hzero : shift 0 = 0) (hne : ∀ h, h ≠ 0 → shift h ≠ 0)
    (c : L) (p : W.FunctionField →ₐ[L] V.FunctionField)
    (hx : p (traceGenericX W) = (∑ h, A.τ (shift h) (traceGenericX V)) -
        algebraMap L V.FunctionField c)
    (hy : p (traceGenericY W) = ∑ h, A.τ (shift h) (traceGenericY V)) :
    (A.F 0 (p (traceGenericX W))).order = -2 ∧
      (A.F 0 (p (traceGenericY W))).order = -3 := by
  classical
  let s := Finset.univ.erase (0 : H)
  have split (z : V.FunctionField) : (∑ h, A.τ (shift h) z) =
      z + ∑ h ∈ s, A.τ (shift h) z := by
    have e := Finset.add_sum_erase (Finset.univ : Finset H)
      (fun h => A.τ (shift h) z) (Finset.mem_univ (0 : H))
    rw [hzero,A.zero] at e
    exact e.symm
  have away (h : H) (hh : h ∈ s) := trace_expansion_away V A.F
    (traceGenericX V) (traceGenericY V) A.expansion (shift h)
    (hne h (Finset.mem_erase.mp hh).1)
  have reg (z : V.FunctionField) (hz : ∀ h ∈ s, 0 ≤ (A.F (shift h) z).order) :
      0 ≤ (A.F 0 (∑ h ∈ s, A.τ (shift h) z)).order := by
    rw [map_sum,trace_order_regular]
    intro i hi
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro h hh
    rw [A.translate,zero_add]
    exact (trace_order_regular _).mp (hz h hh) i hi
  have rx := reg (traceGenericX V) (fun h hh => (away h hh).1)
  have ry := reg (traceGenericY V) (fun h hh => (away h hh).2)
  constructor
  · rw [hx,split,add_sub_assoc,map_add]
    refine (veluKeepPole _ _ (by rw [A.ox]; decide) ?_).trans A.ox
    rw [map_sub,(A.F 0).commutes,trace_order_regular]
    intro i hi
    rw [coeff_sub,(trace_order_regular _).mp rx i hi,LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply,coeff_single_of_ne (by omega),sub_zero]
  · rw [hy,split,map_add]
    exact (veluKeepPole _ _ (by rw [A.oy]; decide) ry).trans A.oy

#print axioms firstPeriodVeluOrders
end Q484.MixedSlots
