import Q484.Crystal.FrobFactorEval
import Q484.Crystal.FrobPullDegree
import Q484.Crystal.TraceMultiplication
import Q484.Crystal.TraceFinitePull

namespace Q484.Crystal
open WeierstrassCurve Module
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem exception_frob_eval {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (V : Affine k) [V.IsElliptic] (W : Affine k) [W.IsElliptic]
    (A : TraceAtlas W) (φ : W.Point →+ V.Point)
    (f : V.FunctionField →ₐ[k] W.FunctionField) (ev : tracePullEval A φ f) :
    ∃ (n : ℕ) (T : Affine k) (_ : T.IsElliptic) (B : TraceAtlas T)
      (u : W.Point ≃+ T.Point) (δ : T.Point →+ V.Point)
      (e : T.FunctionField ≃+* W.FunctionField) (g : V.FunctionField →ₐ[k] T.FunctionField),
      δ.comp u.toAddMonoidHom = φ ∧ tracePullEval B δ g ∧
      (letI := g.toRingHom.toAlgebra; Algebra.IsSeparable V.FunctionField T.FunctionField) ∧
      (∀ x, e (g x) ^ (p ^ n) = f x) ∧
      (letI := g.toRingHom.toAlgebra; finrank V.FunctionField T.FunctionField) * p ^ n =
        (letI := f.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField) := by
  letI : ∀ S : Affine k, CharP S.FunctionField p := trace_field_char p
  generalize hd : (letI := f.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField) = d
  induction d using Nat.strong_induction_on generalizing W with
  | ind d ih =>
    by_cases hs : (letI := f.toRingHom.toAlgebra;
      Algebra.IsSeparable V.FunctionField W.FunctionField)
    · refine ⟨0, W, inferInstance, A, AddEquiv.refl _, φ, RingEquiv.refl _, f,
        rfl, ev, hs, ?_, ?_⟩
      · intro x
        simp
      · simpa only [pow_zero, mul_one] using hd
    let T := (W.map (frobeniusEquiv k p).toRingHom).toAffine
    obtain ⟨B⟩ := trace_atlas T
    obtain ⟨δ, g, hδ, hg, eg⟩ :=
      relative_frob_factor_eval W p A B φ f ev (trace_finite_pull W V f) hs
    let m := (letI := g.toRingHom.toAlgebra; finrank V.FunctionField T.FunctionField)
    have hm : m * p = d := by
      have ht := trace_pull_finrank_comp (relativeFrobPull W p) g
      rw [relative_frob_pull_finrank W p, hg] at ht
      exact ht.trans hd
    have hpos : 0 < m := by
      letI := g.toRingHom.toAlgebra
      haveI : Module.Finite V.FunctionField T.FunctionField := trace_finite_pull T V g
      exact finrank_pos
    have hlt : m < d := by
      rw [← hm]
      exact lt_mul_of_one_lt_right hpos (Fact.out : p.Prime).one_lt
    obtain ⟨n, U, hU, C, u, ε, e, b, hε, eb, hb, he, hr⟩ := ih m hlt T B δ g eg rfl
    let σ := (curveFieldEquiv W (frobeniusEquiv k p)).symm
    refine ⟨n + 1, U, hU, C, (curvePointEquiv W (frobeniusEquiv k p)).trans u,
      ε, e.trans σ, b, ?_, eb, hb, ?_, ?_⟩
    · rw [← hδ, ← hε]
      rfl
    · intro x
      rw [pow_succ, pow_mul, RingEquiv.trans_apply, ← map_pow, he]
      exact DFunLike.congr_fun hg x
    · rw [pow_succ, ← mul_assoc, hr]
      exact hm

#print axioms exception_frob_eval

end Q484.Crystal
