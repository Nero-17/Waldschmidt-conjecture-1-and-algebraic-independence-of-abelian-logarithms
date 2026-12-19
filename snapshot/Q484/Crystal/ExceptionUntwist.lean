import Q484.Crystal.ExceptionFrobEval
import Q484.Crystal.ExceptionCommonFiber

namespace Q484.Crystal
open WeierstrassCurve Module Filter
open scoped Classical

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

private theorem exception_coeff_pow (z : LaurentSeries k) (hz : 0 ≤ z.order) (n : ℕ) :
    (z ^ n).coeff 0 = z.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, trace_coeff_zero_mul _ _ _ hz, ih, pow_succ]
    rw [HahnSeries.order_pow, nsmul_eq_mul]
    exact mul_nonneg (by positivity) hz

set_option maxHeartbeats 1500000 in
private theorem exception_target_frob (V U : Affine k) [V.IsElliptic] [U.IsElliptic]
    (fix : U = (V.map (frobeniusEquiv k p).toRingHom).toAffine) :
    ∃ (a : V.Point ≃+ U.Point) (b : V.FunctionField ≃+* U.FunctionField)
      (F : U.FunctionField →ₐ[k] V.FunctionField),
      (∀ x i, affineCoords U (a x) i = affineCoords V x i ^ p) ∧
      (∀ c, b (algebraMap k V.FunctionField c) = algebraMap k U.FunctionField (c ^ p)) ∧
      (∀ x, F (b x) = x ^ p) ∧
      b (traceGenericX V) = traceGenericX U ∧ b (traceGenericY V) = traceGenericY U ∧
      (letI := F.toRingHom.toAlgebra; finrank U.FunctionField V.FunctionField) = p := by
  subst U
  letI : CharP V.FunctionField p := trace_field_char p V
  refine ⟨curvePointEquiv V (frobeniusEquiv k p), curveFieldEquiv V (frobeniusEquiv k p),
    relativeFrobPull V p, ?_, curveFieldEquiv_constant V (frobeniusEquiv k p), ?_,
    curveFieldEquiv_X V _, curveFieldEquiv_Y V _, relative_frob_pull_finrank V p⟩
  · intro x i
    cases x with
    | zero => exact (zero_pow (Fact.out : p.Prime).ne_zero).symm
    | some x y h => cases i <;> rfl
  · intro x
    exact congrArg (fun z : V.FunctionField => z ^ p)
      ((curveFieldEquiv V (frobeniusEquiv k p)).symm_apply_apply x)

set_option maxHeartbeats 2600000 in
theorem exception_untwist (V W : Affine k) [V.IsElliptic] [W.IsElliptic]
    (fix : (V.map (frobeniusEquiv k p).toRingHom).toAffine = V)
    (A : TraceAtlas W) (φ : W.Point →+ V.Point)
    (f : V.FunctionField →ₐ[k] W.FunctionField) (ev : tracePullEval A φ f) :
    ∃ (n : ℕ) (δ : W.Point →+ V.Point) (g : V.FunctionField →ₐ[k] W.FunctionField),
      δ.ker = φ.ker ∧ tracePullEval A δ g ∧
      (letI := g.toRingHom.toAlgebra; Algebra.IsSeparable V.FunctionField W.FunctionField) ∧
      (letI := g.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField) * p ^ n =
        (letI := f.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField) := by
  letI : CharP W.FunctionField p := trace_field_char p W
  obtain ⟨a,b,F,ha,hb,hF,hx,hy,deg⟩ := exception_target_frob p V V fix.symm
  generalize hd : (letI := f.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField) = d
  induction d using Nat.strong_induction_on generalizing φ f with
  | ind d ih =>
    by_cases hs : (letI := f.toRingHom.toAlgebra;
      Algebra.IsSeparable V.FunctionField W.FunctionField)
    · exact ⟨0, φ, f, rfl, ev, hs, by simpa only [pow_zero,mul_one] using hd⟩
    obtain ⟨r, hr⟩ : ∃ r : V.FunctionField →+* W.FunctionField, ∀ x, r x ^ p = f x := by
      letI := f.toRingHom.toAlgebra
      haveI : Module.Finite V.FunctionField W.FunctionField := trace_finite_pull W V f
      obtain ⟨r,hr,_⟩ := frob_extraction V.FunctionField W.FunctionField p
        (frob_weierstrass_finrank W p) hs
      exact ⟨r,fun x => DFunLike.congr_fun hr x⟩
    let g : V.FunctionField →ₐ[k] W.FunctionField :=
      { toRingHom := r.comp b.toRingHom
        commutes' := by
          intro c
          apply (frobenius W.FunctionField p).injective
          change r (b (algebraMap k V.FunctionField c)) ^ p = algebraMap k W.FunctionField c ^ p
          rw [hr, hb, f.commutes, map_pow] }
    have fac : g.comp F = f := by
      apply AlgHom.ext
      intro x
      obtain ⟨y,rfl⟩ := b.surjective x
      change r (b (F (b y))) = f (b y)
      rw [hF, map_pow, map_pow, hr]
    let δ := a.symm.toAddMonoidHom.comp φ
    have ker : δ.ker = φ.ker := by
      ext x
      change a.symm (φ x) = 0 ↔ φ x = 0
      exact map_eq_zero_iff _ a.symm.injective
    have coord (z : V.FunctionField) (hz : b z = z) (i : Bool) (q : W.Point)
        (reg : 0 ≤ (A.F q (g z)).order)
        (val : (A.F q (f z)).coeff 0 = affineCoords V (φ q) i) :
        (A.F q (g z)).coeff 0 = affineCoords V (δ q) i := by
      apply (frobenius k p).injective
      change (A.F q (g z)).coeff 0 ^ p = affineCoords V (δ q) i ^ p
      have eq : g z ^ p = f z := (hr (b z)).trans (congrArg f hz)
      rw [← exception_coeff_pow _ reg, ← map_pow, eq, val, ← ha]
      exact congrArg (fun y => affineCoords V y i) (a.apply_symm_apply (φ q)).symm
    have eg : tracePullEval A δ g := by
      unfold tracePullEval at ev ⊢
      filter_upwards [ev,A.regular (g (traceGenericX V)),A.regular (g (traceGenericY V))]
        with q hq X Y
      exact ⟨coord _ hx false q X hq.1, coord _ hy true q Y hq.2⟩
    let m := (letI := g.toRingHom.toAlgebra; finrank V.FunctionField W.FunctionField)
    have hm : m * p = d := by
      have ht := trace_pull_finrank_comp g F
      rw [deg, fac, mul_comm] at ht
      exact ht.trans hd
    have hpos : 0 < m := by
      letI := g.toRingHom.toAlgebra
      haveI : Module.Finite V.FunctionField W.FunctionField := trace_finite_pull W V g
      exact finrank_pos
    have hlt : m < d := by
      rw [← hm]
      exact lt_mul_of_one_lt_right hpos (Fact.out : p.Prime).one_lt
    obtain ⟨n, ε, t, he, et, ht, hn⟩ := ih m hlt δ g eg rfl
    exact ⟨n+1, ε, t, he.trans ker, et, ht, by rw [pow_succ, ← mul_assoc, hn]; exact hm⟩

theorem exception_prime_model_fixed (E : WeierstrassCurve (ZMod p)) (i : ZMod p →+* k) :
    ((E.map i).map (frobeniusEquiv k p).toRingHom).toAffine = (E.map i).toAffine := by
  have h : (frobeniusEquiv k p).toRingHom.comp i = i := by
    ext x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  rw [WeierstrassCurve.map_map, h]

#print axioms exception_untwist
#print axioms exception_prime_model_fixed

end Q484.Crystal
