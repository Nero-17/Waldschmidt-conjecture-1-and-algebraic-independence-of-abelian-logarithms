import Q484.JointCrystal.Entry75GraphExtension

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
theorem entry75GraphBaseComm {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra F ℂ] (E : WeierstrassCurve F) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ha : represents E T a)
    (f : AddMonoid.End (E.map (algebraMap F ℂ)).toAffine.Point)
    (rat : ∃ S, represents (E.map (algebraMap F ℂ)) S f)
    (comm : ∀ x, f (Point.baseChange (W' := E.toAffine) F ℂ x) =
      Point.baseChange (W' := E.toAffine) F ℂ (a x)) :
    represents (E.map (algebraMap F ℂ)) (MvPolynomial.map (algebraMap F ℂ) ∘ T) f := by
  refine entry75GraphComm E a T ha _ f rat (Point.baseChange (W' := E.toAffine) F ℂ) ?_ ?_ comm
  · intro x y h
    cases x <;> cases y
    · rfl
    · contradiction
    · contradiction
    · rename_i x y hx z w hz
      have eq := congrArg (affineCoords (E.map (algebraMap F ℂ)).toAffine) h
      have ex : algebraMap F ℂ x = algebraMap F ℂ z := congrFun eq false
      have ey : algebraMap F ℂ y = algebraMap F ℂ w := congrFun eq true
      rw [Point.some.injEq]
      exact ⟨(algebraMap F ℂ).injective ex,(algebraMap F ℂ).injective ey⟩
  · intro x hx
    cases x with
    | zero => exact (hx rfl).elim
    | some => funext b; cases b <;> rfl

#print axioms entry75GraphBaseComm
theorem entry75GraphBaseCommEq {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra F ℂ] (E : WeierstrassCurve F) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ha : represents E T a) (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (hw : E.map (algebraMap F ℂ) = W) (f : AddMonoid.End W.toAffine.Point)
    (rat : ∃ S, represents W S f)
    (comm : ∀ x (y : W.toAffine.Point), HEq (Point.baseChange (W' := E.toAffine) F ℂ x) y →
      HEq (Point.baseChange (W' := E.toAffine) F ℂ (a x)) (f y)) :
    represents W (MvPolynomial.map (algebraMap F ℂ) ∘ T) f := by
  subst W
  exact entry75GraphBaseComm E a T ha f rat fun x => (eq_of_heq (comm x _ HEq.rfl)).symm

#print axioms entry75GraphBaseCommEq
end Q484.JointCrystal
