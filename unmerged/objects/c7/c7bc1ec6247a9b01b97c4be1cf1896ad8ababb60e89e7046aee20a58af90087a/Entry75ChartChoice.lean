import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.TraceAtlas
namespace Q484.JointCrystal
open Filter Q484.Crystal WeierstrassCurve.Affine
variable {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k] [CharZero k]
  {W : WeierstrassCurve.Affine k} [W.IsElliptic] [DecidableEq W.FunctionField]

set_option maxHeartbeats 1800000
theorem entry75ChartChoice (A B : TraceAtlas W) (a : AddMonoid.End W.Point)
    (u : W.FunctionField →ₐ[k] W.FunctionField) (hp : tracePullEval A a u) :
    tracePullEval B a u := by
  have same (x : W.FunctionField) : ∀ᶠ p in cofinite,
      (B.F p x).coeff 0 = (A.F p x).coeff 0 := by
    obtain ⟨P,Q,hn,eq⟩ := trace_formula_fraction W x
    subst x
    filter_upwards [trace_formula_nonzero A Q hn,trace_rational_formula A P Q,
      trace_rational_formula B P Q] with p b c d
    exact (d b).trans (c b).symm
  unfold tracePullEval at *
  filter_upwards [hp,same (u (traceGenericX W)),same (u (traceGenericY W))] with p h x y
  exact ⟨x.trans h.1,y.trans h.2⟩

noncomputable def entry75Chart (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    [DecidableEq W.FunctionField] : TraceAtlas W := Classical.choice (trace_atlas W)

theorem entry75ChartIff (a : AddMonoid.End W.Point)
    (u : W.FunctionField →ₐ[k] W.FunctionField) :
    (∃ A : TraceAtlas W, tracePullEval A a u) ↔ tracePullEval (entry75Chart W) a u :=
  ⟨fun ⟨A,h⟩ => entry75ChartChoice A _ a u h, fun h => ⟨_,h⟩⟩
#print axioms entry75ChartIff
end Q484.JointCrystal
