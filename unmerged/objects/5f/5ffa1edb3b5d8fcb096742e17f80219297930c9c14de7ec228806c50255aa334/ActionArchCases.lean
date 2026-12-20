import Q484.HeightFull.VectorCubicLaw

namespace Q484.HeightFull
open Q484.Main Q484.Curve WeierstrassCurve.Affine
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem actionArchCases [DecidableEq ℂ] (W : WeierstrassCurve.Projective ℂ)
    [W.IsElliptic] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P Q R : ellipticTriple W)
    (sum : tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q) :
    vectorCubicCases W.a₄ P.val Q.val R.val := by
  refine ⟨fun p => ?_,fun q => ?_,fun p q => ?_⟩
  · rw [show tripleToAffine W P = 0 from WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero p,
      zero_add] at sum
    exact (tripleToAffine_eq_iff W R Q).mp sum
  · rw [show tripleToAffine W Q = 0 from WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero q,
      add_zero] at sum
    exact (tripleToAffine_eq_iff W R P).mp sum
  let x := P.val 0/P.val 2
  let y := P.val 1/P.val 2
  let u := Q.val 0/Q.val 2
  let v := Q.val 1/Q.val 2
  let E := W.toAffine
  have hn : E.a₁ = 0 := h₁
  have hm : E.a₂ = 0 := h₂
  have hk : E.a₃ = 0 := h₃
  change WeierstrassCurve.Projective.Point.toAffine W R.val =
    WeierstrassCurve.Projective.Point.toAffine W P.val +
    WeierstrassCurve.Projective.Point.toAffine W Q.val at sum
  rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) p,
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr Q.property) q] at sum
  have out (neg : ¬ (x = u ∧ y = E.negY u v)) :
      vectorCubicOutput R.val x y u (E.slope x u y v) := by
    rw [Point.add_some neg] at sum
    have nr : R.val 2 ≠ 0 := by
      intro z
      rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero z] at sum
      exact Point.some_ne_zero _ sum.symm
    rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr R.property) nr,
      Point.some.injEq] at sum
    refine ⟨nr,sum.1.trans (by simp [addX,hn,hm]),sum.2.trans ?_⟩
    rw [addY,negAddY,negY]
    simp only [hn,hk,zero_mul,sub_zero]
    rw [← sum.1]
    ring
  refine ⟨fun eq opp => ?_,fun ne => ?_,fun eq same nz => ?_⟩
  · have neg : y = E.negY u v := by simpa [negY,hn,hk] using opp
    rw [Point.add_of_Y_eq eq neg] at sum
    by_contra nr
    rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr R.property) nr] at sum
    exact Point.some_ne_zero _ sum
  · have h := out (fun h => ne h.1)
    rw [slope_of_X_ne ne] at h
    exact h
  · have ne : y ≠ E.negY u v := by
      intro neg
      have opp : y = -v := by simpa [negY,hn,hk] using neg
      have hv : y = v := same
      apply nz
      linear_combination (opp + hv) / 2
    have sl : E.slope x u y v = (3*x^2+W.a₄)/(2*y) := by
      rw [slope_of_Y_ne eq ne]
      have hv : y = v := same
      simp only [negY,hn,hm,hk,← hv]
      change _ / _ = (3*x^2+E.a₄)/(2*y)
      congr 1 <;> ring
    have h := out (fun h => ne h.2)
    rw [sl] at h
    exact h

#print axioms actionArchCases
end Q484.HeightFull
