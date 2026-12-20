import Q484.JointCrystal.CurveComplexPresentation

namespace Q484.JointCrystal
open WeierstrassCurve.Affine

theorem entry75ComplexNonzero {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    {W : WeierstrassCurve.Affine K} (d : CurvePresentation W L)
    (α : AddMonoid.End (Point (W.baseChange L)))
    (f : AddMonoid.End (Point ((W.baseChange L).baseChange ℂ)))
    (nz : α ≠ 0)
    (comm : ∀ P, f (curveComplexMap W d.A d.b d.c P) = curveComplexMap W d.A d.b d.c (α P)) :
    f ≠ 0 := by
  intro h
  apply nz
  apply AddMonoidHom.ext
  intro P
  apply curveComplexMap_injective W d.A d.b d.c
  exact (comm P).symm.trans (by rw [h]; exact (map_zero (curveComplexMap W d.A d.b d.c)).symm)

theorem entry75ComplexLinear (t : ℂ) (h : ℂ → ℂ) (h0 : h 0 = 0)
    (hd : ∀ z, HasDerivAt h t z) (z : ℂ) : h z = t*z := by
  have he (x : ℂ) : HasDerivAt (fun y => h y - t*y) 0 x := by
    have hx := (hd x).sub ((hasDerivAt_id' x).const_mul t)
    rw [mul_one,sub_self] at hx
    exact hx
  have eq := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (f := fun y => h y - t*y)
    (fun x _ => (he x).differentiableAt.differentiableWithinAt)
    (fun {x} _ => (he x).deriv) (x := z) (y := 0) (Set.mem_univ _) (Set.mem_univ _)
  exact sub_eq_zero.mp (by simpa [h0] using eq)

theorem entry75ComplexLift {G : Type*} [AddCommGroup G]
    (exp : ℂ →+ G) (f : G →+ G) (t : ℂ) (h : ℂ → ℂ) (h0 : h 0 = 0)
    (lift : ∀ z, exp (h z) = f (exp z)) (hd : ∀ z, HasDerivAt h t z) :
    ∀ z, exp (t*z) = f (exp z) := by
  intro z
  rw [← entry75ComplexLinear t h h0 hd z,lift]

#print axioms entry75ComplexNonzero
#print axioms entry75ComplexLift
end Q484.JointCrystal

