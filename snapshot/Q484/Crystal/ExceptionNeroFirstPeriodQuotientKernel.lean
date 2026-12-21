import Q484.Crystal.ExceptionNeroFirstPeriodQuotient

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- Recover the algebraic kernel on the same quotient from the degree torsion,
including the degree-one slot. -/
theorem firstPeriodQuotientKernel {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ]
    {E F : WeierstrassCurve.Affine K} (d : CurveBetti E L)
    (q : Point (E.baseChange L) →+ Point (F.baseChange L))
    (Q : Point ((E.baseChange L).baseChange ℂ) →+ Point ((F.baseChange L).baseChange ℂ))
    (compat : ∀ x, complexPointEmbedding F L (q x) = Q (complexPointEmbedding E L x))
    (j : Fin 4) (kill : ∀ y, Q y = 0 → firstDenominator j ^ 2 • y = 0) :
    q.ker.map (complexPointEmbedding E L) = Q.ker := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change q x = 0 at hx
    change Q (complexPointEmbedding E L x) = 0
    rw [← compat,hx,map_zero]
  · intro hy
    change Q y = 0 at hy
    let n := firstDenominator j ^ 2
    have hn : n ≠ 0 := pow_ne_zero _ (firstDenominator_ne j)
    let e := algebraicPeriodEquiv E L d.exp d.Λ d.hexp d.hinj d.exactness n hn (d.ha n hn)
    let t : killedBy n (Point ((E.baseChange L).baseChange ℂ)) := ⟨y,kill y hy⟩
    have he : complexPointEmbedding E L (e.symm t).val = y :=
      congrArg Subtype.val (e.apply_symm_apply t)
    refine ⟨(e.symm t).val,?_,he⟩
    change q (e.symm t).val = 0
    apply complexPointEmbedding_injective F L
    rw [compat,he,hy,map_zero]

#print axioms firstPeriodQuotientKernel
end Q484.Crystal.NeroFirstCopy
