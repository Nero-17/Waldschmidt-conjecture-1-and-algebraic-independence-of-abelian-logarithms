import Q484.Crystal.TraceVariableChange
import Q484.Crystal.TraceChangeRational

namespace Q484.Crystal.NeroFirstCopy
open Filter MvPolynomial WeierstrassCurve

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

theorem specialN7LinearRational {V T : Affine L} [V.IsElliptic] [T.IsElliptic]
    (e : V.Point ≃+ T.Point) (he : traceLinearCoords e) :
    TraceRationalMap e.toAddMonoidHom := by
  obtain ⟨a,b,c,d,t,h⟩ := he
  refine ⟨fun u => if u then C c * X true + C d * X false + C t
    else C a * X false + C b, fun _ => 1, ?_⟩
  filter_upwards [show ∀ᶠ p : V.Point in cofinite, p ≠ 0 from
    eventually_cofinite.mpr (by simp)] with p hp
  intro u
  rw [map_one, div_one]
  refine ⟨one_ne_zero, ?_⟩
  cases u
  · simp only [Bool.false_eq_true, ite_false, map_add, map_mul, eval_C, eval_X]
    first | exact (h p hp).1 | exact (h p hp).1.symm
  · simp only [ite_true, map_add, map_mul, eval_C, eval_X]
    first | exact (h p hp).2 | exact (h p hp).2.symm

theorem specialN7Equiv (W E : WeierstrassCurve L) [W.IsElliptic] [E.IsElliptic]
    (v : VariableChange L) (h : v • W = E) :
    ∃ e : W.toAffine.Point ≃+ E.toAffine.Point,
      TraceRationalMap e.toAddMonoidHom ∧ TraceRationalMap e.symm.toAddMonoidHom := by
  subst E
  obtain ⟨e,he,hi⟩ := trace_variable_change W v
  exact ⟨e, specialN7LinearRational e he, specialN7LinearRational e.symm hi⟩

#print axioms specialN7Equiv
end Q484.Crystal.NeroFirstCopy
