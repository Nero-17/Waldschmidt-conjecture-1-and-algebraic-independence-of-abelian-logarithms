import Q484.CrystalFull.LiftInverse
import Q484.CrystalFull.LiftRationalDefinition

namespace Q484.CrystalFull
open Q484.Crystal Filter

theorem finite_kernel_of_graph {k : Type*} [Field k] [DecidableEq k]
    {Y : WeierstrassCurve k} [Y.IsElliptic] {a : AddMonoid.End Y.toAffine.Point}
    {T : Bool × Bool → MvPolynomial Bool k} (h : represents Y T a) : Finite a.ker := by
  unfold represents at h
  have fin : Set.Finite (a.ker : Set Y.toAffine.Point) :=
    (eventually_cofinite.mp h).subset (fun x hx good => good.2.2.1 hx)
  exact fin

/- The two actions on function fields commute with the actual pullback
of the marking. Both pullbacks are uniquely determined by the graphs. -/
set_option maxHeartbeats 1900000 in
theorem marking_on_function_fields {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [Infinite k]
    (D Y : WeierstrassCurve k) [D.IsElliptic] [Y.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] [DecidableEq Y.toAffine.FunctionField]
    (A : TraceAtlas D.toAffine) (B : TraceAtlas Y.toAffine)
    (e : D.toAffine.Point ≃+ Y.toAffine.Point) (he : traceLinearCoords e)
    (a : AddMonoid.End D.toAffine.Point) (b : AddMonoid.End Y.toAffine.Point)
    (T U : Bool × Bool → MvPolynomial Bool k)
    (ga : represents D T a) (gb : represents Y U b) (comm : ∀ x, e (a x) = b (e x)) :
    ∃ (f : Y.toAffine.FunctionField ≃ₐ[k] D.toAffine.FunctionField)
      (u : D.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
      (v : Y.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField),
      tracePullEval A e.toAddMonoidHom f.toAlgHom ∧
      tracePullEval B e.symm.toAddMonoidHom f.symm.toAlgHom ∧
      tracePullEval A a u ∧ tracePullEval B b v ∧
      u.comp f.toAlgHom = f.toAlgHom.comp v := by
  haveI := finite_kernel_of_graph ga
  haveI := finite_kernel_of_graph gb
  haveI : Finite e.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [trace_equiv_kernel]; decide)
  haveI : Infinite D.toAffine.Point := infinite_affine_points _
  obtain ⟨f,hf,hi⟩ := trace_linear_equiv A B e he (inverse_linear_marking e he)
  obtain ⟨u,hu⟩ := (trace_rational_map_iff A A a).mp (rational_of_graph _ _ _ ga)
  obtain ⟨v,hv⟩ := (trace_rational_map_iff B B b).mp (rational_of_graph _ _ _ gb)
  refine ⟨f,u,v,hf,hi,hu,hv,?_⟩
  have eq : e.toAddMonoidHom.comp a = b.comp e.toAddMonoidHom := AddMonoidHom.ext comm
  have h := trace_formula_compose A A a e.toAddMonoidHom u f.toAlgHom hu hf
  rw [eq] at h
  exact trace_formula_unique A _ _ _ h (trace_formula_compose A B _ _ _ _ hf hv)

end Q484.CrystalFull

