import Q484.Crystal.TraceFormulaExists

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial WeierstrassCurve.Affine

theorem deuring72_eval_fraction {L : Type*} [Field L] [DecidableEq L]
    {V : WeierstrassCurve.Affine L} [V.IsElliptic] [DecidableEq V.FunctionField]
    (A : TraceAtlas V) (P Q R S : MvPolynomial Bool L)
    (hQ : aeval (traceFormulaCoords V) Q ≠ 0)
    (hS : aeval (traceFormulaCoords V) S ≠ 0)
    (eq : aeval (traceFormulaCoords V) P / aeval (traceFormulaCoords V) Q =
      aeval (traceFormulaCoords V) R / aeval (traceFormulaCoords V) S) :
    ∀ᶠ x in cofinite, eval (affineCoords V x) S ≠ 0 ∧
      eval (affineCoords V x) P / eval (affineCoords V x) Q =
      eval (affineCoords V x) R / eval (affineCoords V x) S := by
  filter_upwards [trace_formula_nonzero A Q hQ, trace_formula_nonzero A S hS,
    trace_rational_formula A P Q, trace_rational_formula A R S] with x hq hs hp hr
  refine ⟨hs, ?_⟩
  rw [← hp hq, ← hr hs, eq]

#print axioms deuring72_eval_fraction

end Q484.CrystalFull
