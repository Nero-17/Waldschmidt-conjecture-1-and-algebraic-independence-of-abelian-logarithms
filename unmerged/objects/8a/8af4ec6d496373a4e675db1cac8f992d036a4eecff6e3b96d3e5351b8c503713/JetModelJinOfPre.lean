import Q484.CrystalFull.JetModelJinTwo
namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelJinOfPre (n : ℕ)
    (test : ∀ x y : k, ∀ h : D.toAffine.Nonsingular x y,
       (2:ℕ) • (Point.some x y h : D.toAffine.Point) ≠ 0 →
       (n • (Point.some x y h : D.toAffine.Point) = 0 ↔ (D.preΨ n).eval x = 0)) :
    JetModelDivisionTest D n := by
  intro x y h
  by_cases ht : (2:ℕ) • (Point.some x y h : D.toAffine.Point) = 0
  · exact jetModelJinTwo D x y h ht n
  rw [test x y h ht]
  refine ⟨fun z => ?_,jetModelPreRoot D n x y h ht⟩
  rw [ΨSq,eval_mul,eval_pow,z,zero_pow (by decide : 2 ≠ 0),zero_mul]
end Q484.CrystalFull
