import Q484.Crystal.TraceFormulaCompose
import Q484.Crystal.TraceAtlasFactorEval

namespace Q484.MixedSlots
open Q484.Crystal Filter

theorem firstPeriodVeluExtend {L : Type*} [Field L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [Infinite V.Point]
    (A : TraceAtlas V) (q ψ : V.Point →+ W.Point) [Finite q.ker] [Finite ψ.ker]
    (p : W.FunctionField →ₐ[L] V.FunctionField)
    (hq : tracePullEval A q p) (hψ : tracePullEval A ψ p) : q = ψ := by
  have avoid : ∀ᶠ z : W.Point in cofinite, z ≠ 0 := by
    apply eventually_cofinite.mpr
    simpa using (Set.finite_singleton (0 : W.Point))
  have e : ∀ᶠ z in cofinite, q z = ψ z := by
    filter_upwards [hq, hψ, (trace_kernel_cofinite q).eventually avoid,
      (trace_kernel_cofinite ψ).eventually avoid] with z a b h k
    have hx := a.1.symm.trans b.1
    have hy := a.2.symm.trans b.2
    generalize q z = u at h hx hy ⊢
    generalize ψ z = v at k hx hy ⊢
    cases u with
    | zero => exact (h rfl).elim
    | some x y hxy =>
      cases v with
      | zero => exact (k rfl).elim
      | some x' y' hxy' =>
        change x = x' at hx
        change y = y' at hy
        subst x'
        subst y'
        rfl
  apply AddMonoidHom.ext
  intro x
  have shifted : ∀ᶠ y in cofinite, q (x + y) = ψ (x + y) := by
    apply eventually_cofinite.mpr
    exact (eventually_cofinite.mp e).preimage
      (show Set.InjOn (fun y => x + y) _ from (add_right_injective x).injOn)
  obtain ⟨y, h, k⟩ := (e.and shifted).exists
  rw [map_add, map_add, h] at k
  exact add_right_cancel k

#print axioms firstPeriodVeluExtend
end Q484.MixedSlots
