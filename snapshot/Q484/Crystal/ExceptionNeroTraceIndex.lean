import Q484.Crystal.TraceEndRing
import Q484.Crystal.ExceptionNeroTensorIndex
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  {V W : Affine L} [V.IsElliptic] [W.IsElliptic]

def tracePush (f : V.Point →+ W.Point) (g : W.Point →+ V.Point)
    [Finite f.ker] [Finite g.ker] (hf : TraceRationalMap f) (hg : TraceRationalMap g) :
    traceEndRing V →+ traceEndRing W where
  toFun s := ⟨f.comp (s.val.comp g), by
    classical
    by_cases h : s.val = 0
    · have hz : f.comp (s.val.comp g) = (0 : AddMonoid.End W.Point) := by
        ext x
        change f (s.val (g x)) = 0
        rw [h]
        exact map_zero f
      rw [hz]
      exact (traceEndRing W).zero_mem
    haveI := trace_rational_finite s.val s.property h (trace_two_surjective_auto V)
    obtain ⟨A⟩ := trace_atlas V
    obtain ⟨B⟩ := trace_atlas W
    obtain ⟨u,hu⟩ := (trace_rational_map_iff A B f).mp hf
    obtain ⟨v,hv⟩ := (trace_rational_map_iff B A g).mp hg
    obtain ⟨a,ha⟩ := (trace_rational_map_iff A A s.val).mp s.property
    obtain ⟨P,Q,_,ev⟩ := trace_formula_exists B ((f.comp s.val).comp g)
      (v.comp (a.comp u)) (trace_formula_compose B A g (f.comp s.val) v (a.comp u) hv
        (trace_formula_compose A A s.val f a u ha hu))
    exact ⟨P,Q,ev⟩⟩
  map_zero' := by
    apply Subtype.ext
    ext x
    change f 0 = 0
    exact map_zero f
  map_add' := by
    intro s t
    apply Subtype.ext
    ext x
    exact map_add f (s.val (g x)) (t.val (g x))

theorem tracePush_double (f : V.Point →+ W.Point) (g : W.Point →+ V.Point)
    [Finite f.ker] [Finite g.ker] (hf : TraceRationalMap f) (hg : TraceRationalMap g)
    (n : ℕ) (h : ∀ x, g (f x) = n • x) (s : traceEndRing V) :
    tracePush g f hg hf (tracePush f g hf hg s) = n • n • s := by
  apply Subtype.ext
  ext x
  change g (f (s.val (g (f x)))) = n • n • s.val x
  rw [h, h, map_nsmul]

def traceIndex (f : V.Point →+ W.Point) (g : W.Point →+ V.Point)
    [Finite f.ker] [Finite g.ker] (hf : TraceRationalMap f) (hg : TraceRationalMap g)
    (n : ℕ) (hn : n ≠ 0) (h : ∀ x, g (f x) = n • x) (j : ∀ y, f (g y) = n • y) :
    (traceEndRing V ⊗[ℤ] ℚ) ≃+ (traceEndRing W ⊗[ℤ] ℚ) :=
  tensorIndex _ _ n hn (tracePush_double f g hf hg n h) (tracePush_double g f hg hf n j)

#print axioms traceIndex
end
end Q484.Crystal.NeroFirstCopy
