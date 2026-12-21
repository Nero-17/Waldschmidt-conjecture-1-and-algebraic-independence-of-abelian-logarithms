import Q484.HeightFull.ActualPolarLaw

namespace Q484.HeightFull
variable {R : Type*} [CommRing R]

theorem actualPolarLawExpand (a b l c s : R) :
    s ^ 3 + a * s * (l*s+c)^2 + b * (l*s+c)^3 - (l*s+c) =
    (1 + a*l^2 + b*l^3)*s^3 + (2*a*l*c + 3*b*l^2*c)*s^2 +
      (a*c^2 + 3*b*l*c^2 - l)*s - c*(1-b*c^2) := by ring

/-- The divided difference includes the tangent case. The third root
is defined by the quadratic coefficient, so no root separation is used. -/
theorem actualPolarLawVieta (D E F G s t u : R)
    (root : D*s^3 + E*s^2 + F*s - G = 0)
    (secant : D*(s^2+s*t+t^2) + E*(s+t) + F = 0)
    (third : D*(s+t+u) + E = 0) :
    D*s*t*u = G ∧ D*(s*t+s*u+t*u) = F := by
  have h : D*(s*t+s*u+t*u) = F := by
    linear_combination (s+t)*third - secant
  refine ⟨?_,h⟩
  linear_combination root - s^2*third + s*h

/-- s,t,u are the parameters of the three intersections, the last
being the negative of the output. The regular correction does not
require the intercept or any of the parameters to be a unit. -/
theorem actualPolarLawTriple (a b l c : R) (hv : IsUnit (1-b*c^2)) :
    ∃ z : R, (∃ q, z = c*q) ∧
      ∀ s t u m r p q : R,
      (1+a*l^2+b*l^3)*s*t*u = c*(1-b*c^2) →
      (1+a*l^2+b*l^3)*(s*t+s*u+t*u) = a*c^2+3*b*l*c^2-l →
      c*m = l → IsUnit c → s*r = 1 → t*p = 1 → u*q = 1 →
      -m-r-p-q = z := by
  obtain ⟨v,hv⟩ := hv.exists_right_inv
  refine ⟨c * (-(a+2*b*l)*v), ⟨_,rfl⟩, ?_⟩
  intro s t u m r p q hG hF hm hc hr hp hq
  let D := 1+a*l^2+b*l^3
  have hs : c*(1-b*c^2)*(r+p+q) = a*c^2+3*b*l*c^2-l := by
    rw [← hG,← hF]
    change D*s*t*u*(r+p+q) = D*(s*t+s*u+t*u)
    linear_combination D*t*u*hr + D*s*u*hp + D*s*t*hq
  have eq : c*((-m-r-p-q)*(1-b*c^2)) = c*(c * (-(a+2*b*l))) := by
    linear_combination -hs - (1-b*c^2)*hm
  obtain ⟨i,hi⟩ := hc.exists_right_inv
  have eq' : (-m-r-p-q)*(1-b*c^2) = c * (-(a+2*b*l)) := by
    calc
      _ = (c*i)*((-m-r-p-q)*(1-b*c^2)) := by rw [hi,one_mul]
      _ = (c*((-m-r-p-q)*(1-b*c^2)))*i := by ring
      _ = _ := by rw [eq, mul_right_comm c _ i,hi,one_mul]
  rw [← mul_assoc c,← eq',mul_assoc, hv,mul_one]

#print axioms actualPolarLawExpand
#print axioms actualPolarLawVieta
#print axioms actualPolarLawTriple
end Q484.HeightFull
