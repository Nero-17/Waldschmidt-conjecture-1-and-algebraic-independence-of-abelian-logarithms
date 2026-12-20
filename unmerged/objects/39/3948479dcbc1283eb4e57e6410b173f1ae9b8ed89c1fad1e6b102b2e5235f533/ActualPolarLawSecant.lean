import Q484.HeightFull.ActualPolarSecant
import Q484.HeightFull.ActualPolarLawVieta
namespace Q484.HeightFull
set_option maxHeartbeats 1200000

theorem actualPolarLawSecant {R : Type} [CommRing R] (a b s w t v : R)
    (hs : w * (1 - a*s*w - b*w^2) = s^3)
    (ht : v * (1 - a*t*v - b*v^2) = t^3)
    (unit : IsUnit (1 - a*s*(v+w) - b*(v^2+v*w+w^2))) :
    ∃ l c : R, w = l*s+c ∧ v = l*t+c ∧
      (s = 0 → w = 0 → t = 0 → v = 0 → l = 0 ∧ c = 0) ∧
      (IsUnit (1+a*l^2+b*l^3) → IsUnit (1-b*c^2) →
        ∃ u z : R, (1+a*l^2+b*l^3)*(s+t+u) + (2*a*l*c+3*b*l^2*c) = 0 ∧
          (l*u+c) * (1-a*u*(l*u+c)-b*(l*u+c)^2) = u^3 ∧
          (∃ j, z = c*j) ∧
          ∀ m r p q : R, c*m = l → s*r = 1 → t*p = 1 → u*q = 1 →
            -m-r-p-q = z) := by
  obtain ⟨l,c,hw,hv,hsec,hzero⟩ := actualPolarSecant a b s w t v hs ht unit
  refine ⟨l,c,hw,hv,hzero,?_⟩
  intro lead denom
  let D := 1+a*l^2+b*l^3
  let E := 2*a*l*c+3*b*l^2*c
  let F := a*c^2+3*b*l*c^2-l
  let G := c*(1-b*c^2)
  obtain ⟨i,hi⟩ := lead.exists_right_inv
  let u := -E*i-s-t
  have third : D*(s+t+u)+E = 0 := by
    unfold u D
    linear_combination -E * hi
  have hroot : D*s^3+E*s^2+F*s-G = 0 := by
    rw [hw] at hs
    unfold D E F G
    rw [← actualPolarLawExpand]
    linear_combination -hs
  have diff : D*(s^2+s*t+t^2)+E*(s+t)+F = 0 := by
    rw [hw,hv] at hsec
    unfold D E F
    linear_combination -hsec
  obtain ⟨prod,pair⟩ := actualPolarLawVieta D E F G s t u hroot diff third
  obtain ⟨z,hz,law⟩ := actualPolarLawTriple a b l c denom
  refine ⟨u,z,third,?_,hz,?_⟩
  · have eq : D*u^3+E*u^2+F*u-G = 0 := by
      linear_combination u^2 * third - u * pair + prod
    unfold D E F G at eq
    rw [← actualPolarLawExpand] at eq
    linear_combination -eq
  intro m r p q hm hr hp hq
  have hc : c*((1-b*c^2)*i*r*p*q) = 1 := by
    calc
      _ = G*i*r*p*q := by unfold G; ring
      _ = (D*i)*(s*r)*(t*p)*(u*q) := by rw [← prod]; ring
      _ = 1 := by unfold D; rw [hi,hr,hp,hq]; ring
  have hc' : IsUnit c := ⟨⟨c,_,hc,(mul_comm _ _).trans hc⟩, rfl⟩
  exact law s t u m r p q prod pair hm hc' hr hp hq

#print axioms actualPolarLawSecant
end Q484.HeightFull
