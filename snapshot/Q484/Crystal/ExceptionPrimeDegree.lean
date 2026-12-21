import Q484.Crystal.ExceptionUntwist
import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceGenericFiber

namespace Q484.Crystal
open WeierstrassCurve Module
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem exception_prime_degree {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (V W : Affine k) [V.IsElliptic] [W.IsElliptic] (law : TraceGenericFiber k)
    (fix : (V.map (frobeniusEquiv k p).toRingHom).toAffine = V)
    (ss : ∀ x : W.Point, p • x = 0 → x = 0)
    (A : TraceAtlas W) (φ : W.Point →+ V.Point) [Finite φ.ker]
    (f : V.FunctionField →ₐ[k] W.FunctionField) (ev : tracePullEval A φ f) :
    ∃ (n : ℕ) (δ : W.Point →+ V.Point) (g : V.FunctionField →ₐ[k] W.FunctionField),
      δ.ker = φ.ker ∧ tracePullEval A δ g ∧
      (letI := g.toRingHom.toAlgebra; Algebra.IsSeparable V.FunctionField W.FunctionField ∧
        finrank V.FunctionField W.FunctionField = Nat.card φ.ker) ∧
      Nat.Coprime p (Nat.card φ.ker) ∧ Nat.card φ.ker * p ^ n =
        (letI := f.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField) := by
  obtain ⟨n, δ, g, ker, eg, hs, hd⟩ := exception_untwist p V W fix A φ f ev
  letI := g.toRingHom.toAlgebra
  haveI : Algebra.IsSeparable V.FunctionField W.FunctionField := hs
  have h := trace_fiber_law_of_generic (trace_generic_fiber law W V) A δ g eg hs
  rw [Field.finSepDegree_eq_finrank_of_isSeparable, ker] at h
  refine ⟨n,δ,g,ker,eg,⟨hs,h⟩,exception_separable_degree p φ ss _ rfl,?_⟩
  rw [← h]
  exact hd

#print axioms exception_prime_degree

end Q484.Crystal
