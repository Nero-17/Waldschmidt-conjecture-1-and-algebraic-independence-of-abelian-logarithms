import Q484.HeightFull.ActualPolarSecant
namespace Q484.HeightFull
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1100000

private theorem actualPolarLawUnitFactor (x y : R) (h : IsUnit (x*y)) : IsUnit x := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  rw [mul_assoc] at hv
  exact ⟨⟨x,_,hv,(mul_comm _ _).trans hv⟩,rfl⟩

/-- All three denominators can be chosen on a single principal open,
before dividing out the secant slope. Its defining section is 1 at O × O. -/
theorem actualPolarLawUnits (a b s w t v : R) :
    let d := 1-a*s*(v+w)-b*(v^2+v*w+w^2)
    let n := t^2+t*s+s^2+a*v^2
    let H := d * ((d^3+a*n^2*d+b*n^3) * (d^2-b*(w*d-n*s)^2))
    (s=0 → w=0 → t=0 → v=0 → H=1) ∧
    (IsUnit H → IsUnit d ∧ ∀ l c : R, l*d=n → w=l*s+c →
      IsUnit (1+a*l^2+b*l^3) ∧ IsUnit (1-b*c^2)) := by
  intro d n H
  constructor
  · intro hs hw ht hv
    simp [H,d,n,hs,hw,ht,hv]
  intro hu
  have den := actualPolarLawUnitFactor d _ hu
  have pair := actualPolarLawUnitFactor _ d (show IsUnit
      (((d^3+a*n^2*d+b*n^3) * (d^2-b*(w*d-n*s)^2))*d) from by
        rw [mul_comm]; exact hu)
  refine ⟨den,?_⟩
  intro l c hl hw
  have eq : (d^3+a*n^2*d+b*n^3) * (d^2-b*(w*d-n*s)^2) =
      ((1+a*l^2+b*l^3) * (1-b*c^2))*d^5 := by
    rw [← hl,hw]
    ring
  rw [eq] at pair
  have h := actualPolarLawUnitFactor _ _ pair
  exact ⟨actualPolarLawUnitFactor _ _ h,
    actualPolarLawUnitFactor (1-b*c^2) (1+a*l^2+b*l^3) (by rw [mul_comm]; exact h)⟩

#print axioms actualPolarLawUnits
end Q484.HeightFull

