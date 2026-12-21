import Q484.Crystal.FrobPullDegree

namespace Q484.Crystal
open WeierstrassCurve Module

set_option maxHeartbeats 1200000 in
theorem exception_frob_factor {k M : Type*} [Field k] [Field M] [Algebra k M]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (W : Affine k) (f : M →ₐ[k] W.FunctionField)
    (fin : letI := f.toRingHom.toAlgebra; Module.Finite M W.FunctionField) :
    ∃ (n : ℕ) (T : Affine k) (e : T.FunctionField ≃+* W.FunctionField)
      (g : M →ₐ[k] T.FunctionField),
      (letI := g.toRingHom.toAlgebra; Module.Finite M T.FunctionField ∧
        Algebra.IsSeparable M T.FunctionField) ∧
      (∀ x, e (g x) ^ (p ^ n) = f x) ∧
      (letI := g.toRingHom.toAlgebra; finrank M T.FunctionField) * p ^ n =
        (letI := f.toRingHom.toAlgebra; finrank M W.FunctionField) := by
  haveI : ∀ S : Affine k, CharP S.FunctionField p := by
    intro S
    constructor
    intro n
    rw [← map_natCast (algebraMap k S.FunctionField) n, ← CharP.cast_eq_zero_iff k p n]
    exact map_eq_zero_iff _ (algebraMap k S.FunctionField).injective
  generalize hd : (letI := f.toRingHom.toAlgebra; finrank M W.FunctionField) = d
  induction d using Nat.strong_induction_on generalizing W f with
  | ind d ih =>
    by_cases hs : (letI := f.toRingHom.toAlgebra; Algebra.IsSeparable M W.FunctionField)
    · refine ⟨0, W, RingEquiv.refl _, f, ⟨fin, hs⟩, ?_, ?_⟩
      · intro x
        simp
      · simpa only [pow_zero, mul_one] using hd
    obtain ⟨g, hg, _⟩ := relative_frob_pull_factor W p f fin hs
    let T := W.map (frobeniusEquiv k p).toRingHom
    let m := (letI := g.toRingHom.toAlgebra; finrank M T.FunctionField)
    have hm : m * p = d := by
      have ht := trace_pull_finrank_comp (relativeFrobPull W p) g
      rw [relative_frob_pull_finrank W p, hg] at ht
      exact ht.trans hd
    have hdpos : 0 < d := by
      rw [← hd]
      letI := f.toRingHom.toAlgebra
      haveI : Module.Finite M W.FunctionField := fin
      exact finrank_pos
    have hpos : 0 < m := Nat.pos_of_ne_zero (fun hz => by
      rw [hz, zero_mul] at hm
      exact hdpos.ne hm)
    have hlt : m < d := by
      rw [← hm]
      exact lt_mul_of_one_lt_right hpos (Fact.out : p.Prime).one_lt
    have fg : (letI := g.toRingHom.toAlgebra; Module.Finite M T.FunctionField) := by
      letI := g.toRingHom.toAlgebra
      exact Module.finite_of_finrank_pos hpos
    obtain ⟨n, U, e, b, hb, he, hr⟩ := ih m hlt T g fg rfl
    let σ := (curveFieldEquiv W (frobeniusEquiv k p)).symm
    refine ⟨n + 1, U, e.trans σ, b, hb, ?_, ?_⟩
    · intro x
      rw [pow_succ, pow_mul, RingEquiv.trans_apply, ← map_pow, he]
      exact DFunLike.congr_fun hg x
    · rw [pow_succ, ← mul_assoc, hr]
      exact hm

#print axioms exception_frob_factor

end Q484.Crystal
