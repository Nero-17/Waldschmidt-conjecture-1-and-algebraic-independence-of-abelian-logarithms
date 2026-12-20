import Q484.HeightFull.PicIdealChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Main Q484.Curve WeierstrassCurve.Affine
open scoped Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem picIdealReducedChord {K : Type} [Field K] [Algebra K ℂ]
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsReduced T.left]
    (W : WeierstrassCurve.Projective ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x y u v s z : Γ(T.left, ⊤))
    (coords : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∃ P Q R : ellipticTriple W,
        tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q ∧
        P.val 2 ≠ 0 ∧ Q.val 2 ≠ 0 ∧ R.val 1 ≠ 0 ∧
        P.val 0/P.val 2 = ev p x ∧ P.val 1/P.val 2 = ev p y ∧
        Q.val 0/Q.val 2 = ev p u ∧ Q.val 1/Q.val 2 = ev p v ∧
        ev p s = -(R.val 0/R.val 1) ∧ ev p z = R.val 2/R.val 1) :
    (1+v*z)*(x-u) = (s+u*z)*(y-v) := by
  apply sub_eq_zero.mp
  apply picIdealComplexExt T
  intro p
  simp only [map_mul,map_sub,map_add,map_one]
  obtain ⟨P,Q,R,add,hp,hq,hr,hx,hy,hu,hv,hs,hz⟩ := coords p
  by_cases h : ev p x = ev p u
  · rw [h,sub_self,mul_zero]
    have eq := hx.trans (h.trans hu.symm)
    have hP := (WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hp).mp
      ((ellipticTriple_iff W _).mpr P.property)
    have hQ := (WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hq).mp
      ((ellipticTriple_iff W _).mpr Q.property)
    rcases (Point.X_eq_iff (h₁ := hP) (h₂ := hQ)).mp eq with same|opp
    · have hy' := hy.symm.trans ((Point.some.inj same).2.trans hv)
      rw [hy',sub_self,mul_zero,sub_zero]
    rw [Point.neg_some] at opp
    have hn : W.toAffine.a₁ = 0 := h₁
    have hk : W.toAffine.a₃ = 0 := h₃
    have neg : P.val 1/P.val 2 = -(Q.val 1/Q.val 2) := by
      simpa [negY,hn,hk] using (Point.some.inj opp).2
    have rz := ((actionArchCases W h₁ h₂ h₃ P Q R add).2.2 hp hq).1 eq neg
    have rx := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero R.property.2 rz
    simp [hs,hz,rx,rz]
  have out := ((actionArchCases W h₁ h₂ h₃ P Q R add).2.2 hp hq).2.1
  simp only [hx,hy,hu,hv] at out
  obtain ⟨nr,_,line⟩ := out h
  rw [hs,hz]

  apply sub_eq_zero.mpr
  have eq : (R.val 1 / R.val 2 + ev p v) * (ev p x - ev p u) =
      (ev p u - R.val 0 / R.val 2) * (ev p y - ev p v) := by
    rw [line]
    have hn := sub_ne_zero.mpr h
    field_simp
    ring
  have e := congrArg (fun t : ℂ => t * R.val 2 / R.val 1) eq
  field_simp at e ⊢
  linear_combination e


#print axioms picIdealReducedChord
end Q484.HeightFull

