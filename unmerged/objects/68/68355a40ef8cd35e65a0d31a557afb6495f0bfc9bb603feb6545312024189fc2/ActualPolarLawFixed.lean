import Q484.HeightFull.ActualPolarLawVieta
namespace Q484.HeightFull
set_option maxHeartbeats 1200000
theorem actualPolarLawFixed {R : Type} [CommRing R] (a b l c v s t u m r p q : R)
    (hv : (1-b*c^2)*v=1)
    (lead : IsUnit (1+a*l^2+b*l^3))
    (hG : (1+a*l^2+b*l^3)*s*t*u = c*(1-b*c^2))
    (hF : (1+a*l^2+b*l^3)*(s*t+s*u+t*u) = a*c^2+3*b*l*c^2-l)
    (hm : c*m=l) (hr : s*r=1) (hp : t*p=1) (hq : u*q=1) :
    -m-r-p-q = c * (-(a+2*b*l)*v) := by
  let D := 1+a*l^2+b*l^3
  obtain ⟨i,hi⟩ := lead.exists_right_inv
  have hc : c*((1-b*c^2)*i*r*p*q) = 1 := by
    calc
      _ = (c*(1-b*c^2))*i*r*p*q := by ring
      _ = (D*i)*(s*r)*(t*p)*(u*q) := by rw [← hG]; unfold D; ring
      _ = 1 := by unfold D; rw [hi,hr,hp,hq]; ring
  have hc' : IsUnit c := ⟨⟨c,_,hc,(mul_comm _ _).trans hc⟩, rfl⟩
  have hs : c*(1-b*c^2)*(r+p+q) = a*c^2+3*b*l*c^2-l := by
    rw [← hG,← hF]
    change D*s*t*u*(r+p+q) = D*(s*t+s*u+t*u)
    linear_combination D*t*u*hr + D*s*u*hp + D*s*t*hq
  have eq : c*((-m-r-p-q)*(1-b*c^2)) = c*(c * (-(a+2*b*l))) := by
    linear_combination -hs - (1-b*c^2)*hm
  obtain ⟨i,hi⟩ := hc'.exists_right_inv
  have eq' : (-m-r-p-q)*(1-b*c^2) = c * (-(a+2*b*l)) := by
    calc
      _ = (c*i)*((-m-r-p-q)*(1-b*c^2)) := by rw [hi,one_mul]
      _ = (c*((-m-r-p-q)*(1-b*c^2)))*i := by ring
      _ = _ := by rw [eq, mul_right_comm c _ i,hi,one_mul]
  rw [← mul_assoc c,← eq',mul_assoc, hv,mul_one]

#print axioms actualPolarLawFixed
end Q484.HeightFull
