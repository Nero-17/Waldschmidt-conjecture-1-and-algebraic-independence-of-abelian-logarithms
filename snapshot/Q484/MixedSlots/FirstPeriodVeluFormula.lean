import Q484.MixedSlots.FirstPeriodVeluSeparable
import Q484.Crystal.TraceFormulaExists

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine Filter MvPolynomial

theorem firstPeriodVeluFormula {L : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [CharP L 3] [PerfectRing L 3]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [CharP V.FunctionField 3] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (q : V.Point →+ W.Point) [Finite q.ker]
    (f : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A q f)
    (ord : (A.F 0 (f (-traceGenericX W / traceGenericY W))).order = 1) :
    (letI := f.toRingHom.toAlgebra
     Algebra.IsSeparable W.FunctionField V.FunctionField) ∧
    ∃ P Q : Bool → MvPolynomial Bool L,
      (∀ b, aeval (traceFormulaCoords V) (Q b) ≠ 0) ∧
      (∀ b, f (traceFormulaCoords W b) =
        aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b)) ∧
      ∀ᶠ x in cofinite, q x ≠ 0 ∧ ∀ b, eval (affineCoords V x) (Q b) ≠ 0 ∧
        eval (affineCoords V x) (P b) / eval (affineCoords V x) (Q b) =
          affineCoords W (q x) b := by
  refine ⟨firstPeriodVeluSeparable (W := W) A f ord,?_⟩
  choose P Q h using fun b => trace_formula_fraction V (f (traceFormulaCoords W b))
  refine ⟨P,Q,fun b => (h b).1,fun b => (h b).2,?_⟩
  have avoid : ∀ᶠ x in cofinite, q x ≠ 0 := by
    change (q.ker : Set V.Point)ᶜ ∈ cofinite
    rw [mem_cofinite, compl_compl]
    exact Set.toFinite _
  refine avoid.and ?_
  unfold tracePullEval at ev
  apply Filter.eventually_all.mpr
  intro b
  filter_upwards [ev, trace_formula_nonzero A (Q b) (h b).1,
    trace_rational_formula A (P b) (Q b)] with x hx hn he
  refine ⟨hn,?_⟩
  rw [← he hn, ← (h b).2]
  cases b
  · exact hx.1
  · exact hx.2

#print axioms firstPeriodVeluFormula
end Q484.MixedSlots
