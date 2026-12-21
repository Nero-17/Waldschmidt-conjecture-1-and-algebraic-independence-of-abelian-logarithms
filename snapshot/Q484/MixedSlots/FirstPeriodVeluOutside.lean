import Q484.Crystal.TraceSepFactor
import Q484.Crystal.TraceOriginPole
import Q484.Crystal.TraceUnramifiedDegree
import Q484.Crystal.TraceChartPullback

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine

set_option maxHeartbeats 1200000 in
theorem firstPeriodVeluOutside {L : Type*} [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (q : V.Point →+ W.Point) [Finite q.ker]
    (p : W.FunctionField →ₐ[L] V.FunctionField) (ep : tracePullEval A q p) :
    ∀ x ∉ q.ker, 0 ≤ (A.F x (p (traceGenericX W))).order ∧
      0 ≤ (A.F x (p (traceGenericY W))).order := by
  have hom := trace_pull_translate A B q p ep
  have pole := trace_origin_pole A B q p hom ep
  let f := (A.F 0).comp p
  obtain ⟨n, hn, ox, oy, _⟩ := trace_parameter_index W f (traceGenericX W) (traceGenericY W)
    ((equation_iff ..).mp (trace_generic_nonsingular W).1) pole
  have ord := trace_scaled_order W f (B.F 0) n hn ox oy B.ox B.oy
  intro x hx
  have ht (z : W.FunctionField) : (A.F x (p z)).order = n * (B.F (q x) z).order := by
    have h := A.translate 0 x (p z)
    rw [zero_add, hom] at h
    have t := B.translate 0 (q x) z
    rw [zero_add] at t
    rw [← h, ← t]
    exact ord (B.τ (q x) z)
  have away := trace_expansion_away W B.F _ _ B.expansion (q x) (show q x ≠ 0 from hx)
  rw [ht, ht]
  exact ⟨mul_nonneg (by omega) away.1, mul_nonneg (by omega) away.2⟩

#print axioms firstPeriodVeluOutside
end Q484.MixedSlots
