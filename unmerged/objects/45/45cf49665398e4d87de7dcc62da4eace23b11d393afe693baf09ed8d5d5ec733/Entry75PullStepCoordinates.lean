import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.TraceSlopeBallSum

namespace Q484.JointCrystal
open Q484.Crystal Filter WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k]
    {W : WeierstrassCurve.Affine k} [W.IsElliptic] [DecidableEq W.FunctionField]
set_option maxHeartbeats 1800000

private def Ev (A : TraceAtlas W) (x : W.FunctionField) (f : W.Point → k) : Prop :=
  ∀ᶠ p in cofinite, (A.F p x).coeff 0 = f p

variable {A : TraceAtlas W} {x y : W.FunctionField} {f g : W.Point → k}

private theorem Ev.mul (h : Ev A x f) (l : Ev A y g) :
    Ev A (x*y) (fun p => f p * g p) := by
  filter_upwards [h,l,A.regular x,A.regular y] with p a b c d
  rw [map_mul, trace_coeff_zero_mul _ _ c d,a,b]

private theorem Ev.add (h : Ev A x f) (l : Ev A y g) :
    Ev A (x+y) (fun p => f p + g p) := by
  filter_upwards [h,l] with p a b
  rw [map_add,HahnSeries.coeff_add,a,b]

private theorem Ev.sub (h : Ev A x f) (l : Ev A y g) :
    Ev A (x-y) (fun p => f p - g p) := by
  filter_upwards [h,l] with p a b
  rw [map_sub,HahnSeries.coeff_sub,a,b]

private theorem Ev.neg (h : Ev A x f) : Ev A (-x) (fun p => -f p) := by
  filter_upwards [h] with p a
  rw [map_neg,HahnSeries.coeff_neg,a]

private theorem Ev.const (A : TraceAtlas W) (c : k) :
    Ev A (algebraMap k W.FunctionField c) (fun _ => c) := by
  filter_upwards with p
  rw [(A.F p).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  simp

private theorem Ev.nonzero (h : Ev A x f) (hn : x ≠ 0) :
    ∀ᶠ p in cofinite, f p ≠ 0 := by
  filter_upwards [h,A.regular x,A.regular x⁻¹] with p a b c
  have e := trace_coeff_zero_mul _ _ b c
  rw [← map_mul,mul_inv_cancel₀ hn,map_one,a] at e
  intro z
  rw [z,zero_mul] at e
  simpa using e

private theorem Ev.div (h : Ev A x f) (l : Ev A y g) (hn : y ≠ 0) :
    Ev A (x/y) (fun p => f p / g p) := by
  filter_upwards [h,l,l.nonzero hn,A.regular (x/y),A.regular y] with p a b c d e
  apply (eq_div_iff c).mpr
  have H := trace_coeff_zero_mul _ _ d e
  rw [← map_mul,div_mul_cancel₀ x hn,a,b] at H
  exact H.symm

private theorem Ev.transfer (B : TraceAtlas W) (h : Ev A x f) : Ev B x f := by
  obtain ⟨P,Q,hn,eq⟩ := trace_formula_fraction W x
  subst x
  filter_upwards [h,trace_formula_nonzero A Q hn,trace_rational_formula A P Q,
    trace_rational_formula B P Q] with p a b c d
  exact (d b).trans ((c b).symm.trans a)
end Q484.JointCrystal
