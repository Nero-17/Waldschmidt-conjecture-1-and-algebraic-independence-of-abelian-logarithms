import Q484.CrystalFull.JetLabelFinite

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve.Affine

variable {K k : Type} [Field K] [Field k] [DecidableEq K] [DecidableEq k]
    {E : WeierstrassCurve K} {D : WeierstrassCurve k}
    {r : E.toAffine.Point → D.toAffine.Point} {N m : ℕ}

theorem jetLabelFiniteAuxOfDouble (Q : E.toAffine.Point) (hq : N • Q = 0)
    (hd : (2 : ℕ) • r Q ≠ 0) : JetLabelFiniteAux E D r N := by
  have hn : r Q ≠ 0 := fun e => hd (by rw [e,smul_zero])
  refine ⟨Q,hq,hn,?_⟩
  generalize r Q = T at hd hn ⊢
  cases T with
  | zero => exact (hn rfl).elim
  | some x y h =>
    change 2*y+D.a₁*x+D.a₃ ≠ 0
    intro he
    have eq : (Point.some x y h : D.toAffine.Point) = -Point.some x y h := by
      rw [Point.neg_some,Point.some.injEq,negY]
      refine ⟨rfl,?_⟩
      linear_combination he
    apply hd
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp eq

theorem jetLabelFiniteAuxOfOdd (add : JetLabelAdd N r) (dvd : m ∣ N) (odd : Odd m)
    (Q : E.toAffine.Point) (hQ : m • Q = 0) (hne : r Q ≠ 0) :
    JetLabelFiniteAux E D r N := by
  apply jetLabelFiniteAuxOfDouble Q (jetLabelMultiple dvd hQ)
  have hm : m • r Q = 0 := (add.torsion dvd ⟨Q,hQ⟩).property
  intro hd
  obtain ⟨l,rfl⟩ := odd
  rw [add_smul,Nat.mul_comm 2 l,mul_smul,hd,smul_zero,one_smul,zero_add] at hm
  exact hne hm

theorem jetLabelFiniteAuxOfIntegral {A : Type} [CommRing A]
    (i : A →+* K) (π : A →+* k) (hr : TracePointResidue i π E D r)
    (add : JetLabelAdd N r) (dvd : m ∣ N) (odd : Odd m)
    (a b : A) (h : E.toAffine.Nonsingular (i a) (i b))
    (ht : m • (Point.some (i a) (i b) h : E.toAffine.Point) = 0) :
    JetLabelFiniteAux E D r N := by
  obtain ⟨_,e⟩ := hr.integral a b h
  apply jetLabelFiniteAuxOfOdd add dvd odd _ ht
  rw [e]
  intro bad
  cases bad

end Q484.CrystalFull
