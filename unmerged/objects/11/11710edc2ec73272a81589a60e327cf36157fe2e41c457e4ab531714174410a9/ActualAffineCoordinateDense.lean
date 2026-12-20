import Q484.HeightFull.PicIdealChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false

theorem actualAffineCoordinateDense {K : Type} [Field K] [Algebra K ℂ]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [IsReduced X.left]
    [IsDomain Γ(X.left,⊤)] (s t d : Γ(X.left,⊤)) (hd : d ≠ 0)
    (h : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ X, p.left.appTop d ≠ 0 →
      p.left.appTop s = p.left.appTop t) : s = t := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d * (s - t) = 0 from ?_)).resolve_left hd
  apply picIdealComplexExt X
  intro p
  rw [map_mul,map_sub,ev_apply,ev_apply,ev_apply]
  by_cases hn : p.left.appTop d = 0
  · rw [hn,map_zero,zero_mul]
  · rw [h p hn,sub_self,mul_zero]

theorem actualAffineCoordinateDenseEv {K : Type} [Field K] [Algebra K ℂ]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    (s t d : Γ(X.left,⊤)) (hd : d ≠ 0)
    (h : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ X, ev p d ≠ 0 → ev p s = ev p t) :
    s = t := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d * (s - t) = 0 from ?_)).resolve_left hd
  apply picIdealComplexExt X
  intro p
  rw [map_mul,map_sub]
  by_cases hn : ev p d = 0
  · rw [hn,zero_mul]
  · rw [h p hn,sub_self,mul_zero]

#print axioms actualAffineCoordinateDense
#print axioms actualAffineCoordinateDenseEv
end Q484.HeightFull

