import Q484.HeightFull.ActionArchCases
import Q484.HeightFull.DescendDense
import Q484.AddSection.Eval

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Main Q484.Curve
open scoped Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem picIdealComplexExt {K : Type} [Field K] [Algebra K ℂ]
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsReduced T.left]
    (f : Γ(T.left, ⊤)) (h : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev p f = 0) :
    f = 0 := by
  by_contra hn
  have ne := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    (mt (basicOpen_eq_bot_iff f).mp hn)
  obtain ⟨_,hp,⟨p,rfl⟩⟩ := (descendDense ℂ T).inter_open_nonempty _
    (T.left.basicOpen f).isOpen ne
  have hz : p.left.appTop f = 0 := by
    apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    exact h p
  change (⊥ : PrimeSpectrum ℂ) ∈ p.left ⁻¹ᵁ (T.left.basicOpen f) at hp
  erw [Scheme.preimage_basicOpen_top,hz,Scheme.basicOpen_zero] at hp
  exact hp

theorem picIdealChord {K : Type} [Field K] [Algebra K ℂ]
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (W : WeierstrassCurve.Projective ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x y u v s z : Γ(T.left, ⊤)) (hd : x-u ≠ 0)
    (coords : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ∃ P Q R : ellipticTriple W,
        tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q ∧
        P.val 2 ≠ 0 ∧ Q.val 2 ≠ 0 ∧ R.val 1 ≠ 0 ∧
        P.val 0/P.val 2 = ev p x ∧ P.val 1/P.val 2 = ev p y ∧
        Q.val 0/Q.val 2 = ev p u ∧ Q.val 1/Q.val 2 = ev p v ∧
        ev p s = -(R.val 0/R.val 1) ∧ ev p z = R.val 2/R.val 1) :
    (1+v*z)*(x-u) = (s+u*z)*(y-v) := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-u)*((1+v*z)*(x-u)-(s+u*z)*(y-v)) = 0 from ?_)).resolve_left hd
  apply picIdealComplexExt T
  intro p
  simp only [map_mul,map_sub,map_add,map_one]
  by_cases h : ev p x = ev p u
  · rw [h,sub_self,zero_mul]
  obtain ⟨P,Q,R,add,hp,hq,hr,hx,hy,hu,hv,hs,hz⟩ := coords p
  have out := ((actionArchCases W h₁ h₂ h₃ P Q R add).2.2 hp hq).2.1
  simp only [hx,hy,hu,hv] at out
  obtain ⟨nr,_,line⟩ := out h
  rw [hs,hz]
  apply mul_eq_zero_of_right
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

#print axioms picIdealComplexExt
#print axioms picIdealChord
end Q484.HeightFull
