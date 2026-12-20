import Q484.Crystal.TraceSurjective
import Q484.CrystalFull.LiftFunctionField

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
set_option maxHeartbeats 1600000

theorem transport_pull_order (A : TraceAtlas V) (B : TraceAtlas W)
    (φ : V.Point →+ W.Point) [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (eval : tracePullEval A φ pull) :
    ∃ n : ℤ, 0 < n ∧ ∀ P z, (A.F P (pull z)).order = n * (B.F (φ P) z).order := by
  obtain ⟨ψ,hx,hy,hom⟩ := trace_rational_pullback A B φ _ _ eval
  have he := trace_generic_ext W ψ pull hx hy
  subst ψ
  have pole := trace_origin_pole A B φ pull hom eval
  let f := (A.F 0).comp pull
  obtain ⟨n,hn,ox,oy,_⟩ := trace_parameter_index W f (traceGenericX W) (traceGenericY W)
    ((equation_iff ..).mp (trace_generic_nonsingular W).1) pole
  have ord := trace_scaled_order W f (B.F 0) n hn ox oy B.ox B.oy
  refine ⟨n,hn,?_⟩
  intro P z
  have ht := A.translate 0 P (pull z)
  rw [zero_add,hom] at ht
  rw [← ht]
  change (f (B.τ (φ P) z)).order = _
  rw [ord,B.translate,zero_add]

theorem transport_graph_order (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) (n : ℤ),
      tracePullEval A a pull ∧ 0 < n ∧
      ∀ P z, (A.F P (pull z)).order = n * (A.F (a P) z).order := by
  haveI := finite_kernel_of_graph ga
  obtain ⟨u,hu⟩ := (trace_rational_map_iff A A a).mp (rational_of_graph _ _ _ ga)
  obtain ⟨n,hn,h⟩ := transport_pull_order A A a u hu
  exact ⟨u,n,hu,hn,h⟩

end Q484.Crystal
