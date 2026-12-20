import Q484.Crystal.TraceFormulaExists

namespace Q484.JointCrystal
open Q484.Crystal Filter WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k]
    {W : WeierstrassCurve.Affine k} [W.IsElliptic] [DecidableEq W.FunctionField]

theorem entry75GraphFinite (A : TraceAtlas W) (a : AddMonoid.End W.Point)
    (u : W.FunctionField →ₐ[k] W.FunctionField) (hu : tracePullEval A a u) :
    Finite a.ker := by
  have hx : traceGenericX W ≠ 0 := by
    intro e
    have ox := A.ox
    rw [e,map_zero,HahnSeries.order_zero] at ox
    omega
  let z := u (traceGenericX W)
  have hz : z ≠ 0 := (map_ne_zero_iff u u.injective).mpr hx
  have good : ∀ᶠ p in cofinite, a p ≠ 0 := by
    unfold tracePullEval at hu
    filter_upwards [hu,A.regular z,A.regular z⁻¹] with p h b c
    have e := trace_coeff_zero_mul _ _ b c
    rw [← map_mul,mul_inv_cancel₀ hz,map_one] at e
    intro hp
    have h0 : (A.F p z).coeff 0 = 0 := h.1.trans (congrArg (fun q => affineCoords W q false) hp)
    rw [h0,zero_mul] at e
    simpa using e
  have fin : Set.Finite (a.ker : Set W.Point) :=
    (eventually_cofinite.mp good).subset (fun _ e h => h e)
  exact fin

theorem entry75GraphTransfer (A B : TraceAtlas W) (a : AddMonoid.End W.Point)
    (u : W.FunctionField →ₐ[k] W.FunctionField) (hu : tracePullEval A a u) :
    tracePullEval B a u := by
  obtain ⟨P,Q,hg,h⟩ := trace_formula_exists A a u hu
  exact trace_formula_eval B a u P Q hg h

theorem entry75GraphCompose [Infinite W.Point] (A B C : TraceAtlas W)
    (a b c : AddMonoid.End W.Point) (u v w : W.FunctionField →ₐ[k] W.FunctionField)
    (hu : tracePullEval A a u) (hv : tracePullEval B b v) (hw : tracePullEval C c w)
    (eq : ∀ p, b (a p) = c p) : u.comp v = w := by
  haveI := entry75GraphFinite A a u hu
  have h := trace_formula_compose A B a b u v hu hv
  rw [show b.comp a = c from AddMonoidHom.ext eq] at h
  exact trace_formula_unique A c _ _ h (entry75GraphTransfer C A c w hw)

#print axioms entry75GraphCompose
end Q484.JointCrystal
