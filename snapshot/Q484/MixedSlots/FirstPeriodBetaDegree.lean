import Q484.Crystal.TraceGenericFiber
import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceDegreeSeparable
import Q484.Crystal.TraceMultiplyInsep

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 2400000

private theorem betaTowerSep {k M N U : Type*} [Field k] [Field M] [Field N] [Field U]
    [Algebra k M] [Algebra k N] [Algebra k U]
    (s : M →ₐ[k] U) (r : N →ₐ[k] M)
    (h : letI := (s.comp r).toRingHom.toAlgebra
         Algebra.IsSeparable N U) :
    letI := r.toRingHom.toAlgebra
    Algebra.IsSeparable N M := by
  letI := s.toRingHom.toAlgebra
  letI := r.toRingHom.toAlgebra
  letI := (s.comp r).toRingHom.toAlgebra
  haveI : IsScalarTower N M U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable N U := h
  exact ⟨fun x => IsSeparable.tower_bot
    (Algebra.IsSeparable.isSeparable N (algebraMap M U x))⟩

theorem firstPeriodBetaDegree {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {V W : WeierstrassCurve.Affine k} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField] [CharP W.FunctionField p]
    (A : TraceAtlas V) (B : TraceAtlas W)
    (β : V.Point →+ W.Point) (γ : W.Point →+ V.Point)
    [Finite β.ker] [Finite γ.ker] [Finite (β.comp γ).ker]
    (hb : TraceRationalMap β) (hg : TraceRationalMap γ)
    (m : ℕ) (hm : 0 < m ^ 2) (primeTo : ¬ p ∣ m ^ 2)
    (comp : ∀ P, (β.comp γ) P = (m ^ 2) • P)
    (mul : TraceMultiplyDegree p W) (law : TraceGenericFiber k) :
    ∃ r : W.FunctionField →ₐ[k] V.FunctionField, tracePullEval A β r ∧
      (letI := r.toRingHom.toAlgebra
       Algebra.IsSeparable W.FunctionField V.FunctionField ∧
       Module.finrank W.FunctionField V.FunctionField = Nat.card β.ker) := by
  obtain ⟨r, er⟩ := (trace_rational_map_iff A B β).mp hb
  obtain ⟨s, es⟩ := (trace_rational_map_iff B A γ).mp hg
  have ec := trace_formula_compose B A γ β s r es er
  obtain ⟨card, deg⟩ := mul B (m ^ 2) hm (β.comp γ) comp
  have dc := (deg (s.comp r) ec).trans ((pow_two (m ^ 2)).trans (card primeTo).symm)
  have sep := betaTowerSep s r
    (trace_degree_separable p B B (β.comp γ) (s.comp r) ec dc).1
  obtain ⟨P,Q,hgen,he⟩ := trace_formula_exists A β r er
  exact ⟨r, er, sep, trace_fiber_degree β r sep
    (trace_generic_fiber law V W β r P Q hgen he)⟩

#print axioms firstPeriodBetaDegree
end Q484.MixedSlots
