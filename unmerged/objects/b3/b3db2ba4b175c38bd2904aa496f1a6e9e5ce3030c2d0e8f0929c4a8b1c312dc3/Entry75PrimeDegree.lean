import Q484.Crystal.PointFrob
import Q484.Crystal.FrobPullDegree
import Q484.Crystal.FrobPullEval
namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Filter
open scoped Classical
set_option maxHeartbeats 1500000

private theorem transportPrimeDegree {K : Type*} [Field K]
    {W : Affine K} [W.IsElliptic] (A : TraceAtlas W)
    (f : AddMonoid.End W.Point) (p : ℕ)
    {T : Affine K} (e : T = W) (u : T.FunctionField →ₐ[K] W.FunctionField)
    (d : letI := u.toRingHom.toAlgebra; Module.finrank T.FunctionField W.FunctionField = p)
    (h : ∀ᶠ P in cofinite, (A.F P (u (traceGenericX T))).coeff 0 = affineCoords W (f P) false ∧
      (A.F P (u (traceGenericY T))).coeff 0 = affineCoords W (f P) true) :
    ∃ v : W.FunctionField →ₐ[K] W.FunctionField, tracePullEval A f v ∧
      @Module.finrank W.FunctionField W.FunctionField _ _ v.toRingHom.toAlgebra.toModule = p := by
  subst T
  exact ⟨u,h,d⟩

theorem entry75PrimeDegree {k K : Type*} [Field k] [Fintype k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (E : Affine k) [(E.baseChange K).toAffine.IsElliptic] (card : Fintype.card k = p ^ 1)
    [CharP (E.baseChange K).toAffine.FunctionField p]
    (A : TraceAtlas (E.baseChange K).toAffine) :
    ∃ v : (E.baseChange K).toAffine.FunctionField →ₐ[K] (E.baseChange K).toAffine.FunctionField,
      tracePullEval A (pointFrob p 1 E (residuePower_fixed_of_card (K:=K) p 1 card)) v ∧
      @Module.finrank (E.baseChange K).toAffine.FunctionField (E.baseChange K).toAffine.FunctionField
        _ _ v.toRingHom.toAlgebra.toModule = p := by
  let W := (E.baseChange K).toAffine
  have fixed (a : k) : frobeniusEquiv K p (algebraMap k K a) = algebraMap k K a := by
    change algebraMap k K a ^ p = _
    simpa using residuePower_fixed_of_card (K:=K) p 1 card a
  have e : (W.map (frobeniusEquiv K p).toRingHom).toAffine = W := by
    change W.map (frobeniusEquiv K p).toRingHom = W
    ext <;> apply fixed
  refine transportPrimeDegree A _ p e (relativeFrobPull W p) (relative_frob_pull_finrank W p) ?_
  have h := relative_frob_pull_eval W p A
  unfold tracePullEval at h
  filter_upwards [h] with P hP
  refine ⟨hP.1.trans ?_,hP.2.trans ?_⟩
  all_goals
    cases P with
    | zero => rfl
    | some x y g =>
      first | change x ^ p = x ^ (p ^ 1) | change y ^ p = y ^ (p ^ 1)
      rw [pow_one]
#print axioms entry75PrimeDegree
end Q484.JointCrystal
