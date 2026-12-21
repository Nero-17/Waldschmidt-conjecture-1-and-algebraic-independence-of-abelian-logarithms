import Q484.Crystal.TraceGeometricLaws

namespace Q484.MixedSlots
open Q484.Crystal Filter HahnSeries WeierstrassCurve.Affine

variable {L H : Type*} [Field L] [DecidableEq L] [Fintype H]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

private theorem veluAtPoint (A : TraceAtlas V) (p : V.Point) (hp : p ≠ 0) :
    (A.F p (traceGenericX V)).coeff 0 = affineCoords V p false ∧
    (A.F p (traceGenericY V)).coeff 0 = affineCoords V p true := by
  have read {w : LaurentSeries L} {x : L} (h : traceExpansion w x) : w.coeff 0 = x := by
    obtain ⟨a,rfl,ha⟩ := h
    change (a : LaurentSeries L).coeff 0 = x
    simpa [PowerSeries.coeff_coe] using ha
  cases p with
  | zero => exact (hp rfl).elim
  | some x y h => exact ⟨read (A.expansion x y h).1,read (A.expansion x y h).2⟩

set_option maxHeartbeats 1200000 in
theorem firstPeriodVeluPull [IsAlgClosed L] [Infinite L]
    (A : TraceAtlas V) (B : TraceAtlas W) (q : V.Point →+ W.Point) [Finite q.ker]
    (shift : H → V.Point) (C : L)
    (coords : ∀ y, y ∉ Set.range shift →
      affineCoords W (q y) false = (∑ h, affineCoords V (y + shift h) false) - C ∧
      affineCoords W (q y) true = ∑ h, affineCoords V (y + shift h) true) :
    ∃ p : W.FunctionField →ₐ[L] V.FunctionField, tracePullEval A q p ∧
      p (traceGenericX W) = (∑ h, A.τ (shift h) (traceGenericX V)) -
        algebraMap L V.FunctionField C ∧
      p (traceGenericY W) = ∑ h, A.τ (shift h) (traceGenericY V) := by
  let X := (∑ h, A.τ (shift h) (traceGenericX V)) - algebraMap L V.FunctionField C
  let Y := ∑ h, A.τ (shift h) (traceGenericY V)
  have away (f : H → V.Point) : ∀ᶠ y in cofinite, y ∉ Set.range f := by
    change (Set.range f)ᶜ ∈ cofinite
    rw [mem_cofinite, compl_compl]
    exact Set.finite_range f
  have ev : ∀ᶠ y in cofinite, (A.F y X).coeff 0 = affineCoords W (q y) false ∧
      (A.F y Y).coeff 0 = affineCoords W (q y) true := by
    filter_upwards [away shift,away (fun h => -shift h)] with y hy hn
    have read (h : H) := veluAtPoint A (y + shift h) (by
      intro e
      exact hn ⟨h,(eq_neg_of_add_eq_zero_left e).symm⟩)
    obtain ⟨hx,hy'⟩ := coords y hy
    constructor
    · unfold X
      rw [hx,map_sub,map_sum,(A.F y).commutes,coeff_sub,coeff_sum,
        LaurentSeries.algebraMap_apply,C_apply,coeff_single_same]
      exact congrArg (fun z : L => z - C) (Finset.sum_congr rfl fun h _ => by
        rw [A.translate]; exact (read h).1)
    · unfold Y
      rw [hy',map_sum,coeff_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [A.translate]; exact (read h).2
  obtain ⟨p,hx,hy,_⟩ := trace_rational_pullback A B q X Y ev
  refine ⟨p,?_,hx,hy⟩
  unfold tracePullEval
  rw [hx,hy]
  exact ev

#print axioms firstPeriodVeluPull
end Q484.MixedSlots
