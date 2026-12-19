import Q484.Crystal.ExceptionNeroFirstPeriodQuotientKernel
import Q484.Crystal.ExceptionNeroFirstPeriodIndex
import Q484.Crystal.ExceptionNeroFirstPeriodOrientation

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem firstPeriodDegree {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ]
    {E F : WeierstrassCurve.Affine K} (d : CurveBetti E L) (t : CurveBetti F L)
    (q : Point (E.baseChange L) →+ Point (F.baseChange L))
    (Q : Point ((E.baseChange L).baseChange ℂ) →+ Point ((F.baseChange L).baseChange ℂ))
    (compat : ∀ x, complexPointEmbedding F L (q x) = Q (complexPointEmbedding E L x))
    (j : Fin 4) (kill : ∀ y, Q y = 0 → firstDenominator j ^ 2 • y = 0)
    (degree : Nat.card q.ker = firstDenominator j ^ 2)
    (c : ℂ) (hc : c ≠ 0) (R : Matrix (Fin 2) (Fin 2) ℤ)
    (natural : ∀ z, Q (d.exp z) = t.exp (c*z))
    (period : ∀ x y : ℤ, c * d.Λ (x,y) =
      t.Λ (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (source : 0 < (d.Λ (1,0)).re * (d.Λ (0,1)).im - (d.Λ (1,0)).im * (d.Λ (0,1)).re)
    (target : 0 < (t.Λ (1,0)).re * (t.Λ (0,1)).im - (t.Λ (1,0)).im * (t.Λ (0,1)).re) :
    R.det = (firstDenominator j : ℤ)^2 := by
  refine firstPeriodIndex d.exp t.exp Q d.Λ t.Λ c hc R (firstDenominator j)
    d.exactness t.exactness d.hexp d.hinj t.hinj natural period
    (firstPeriodOrientation d.Λ t.Λ c R period source target) ?_
  rw [← firstPeriodQuotientKernel d q Q compat j kill,← degree]
  let e : q.ker → q.ker.map (complexPointEmbedding E L) :=
    fun x => ⟨complexPointEmbedding E L x.val, x.val, x.property, rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro x y h
      exact Subtype.ext (complexPointEmbedding_injective E L (congrArg Subtype.val h))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective e he).symm

#print axioms firstPeriodDegree
end Q484.Crystal.NeroFirstCopy
