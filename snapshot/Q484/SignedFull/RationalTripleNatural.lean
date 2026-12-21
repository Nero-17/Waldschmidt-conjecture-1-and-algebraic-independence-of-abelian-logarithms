import Q484.SignedFull.RationalTripleForms
namespace Q484.Signed
open scoped Matrix

theorem rational_natural_matrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω η ω' η' : V} {l μ ν A B C D Ai Bi Ci Di : K}
    (hi : LinearIndependent K ![ω,η])
    (hω : ω' = l • ω) (hη : η' = ν • η + μ • ω)
    (first : A • ω' + B • η' = l • (Ai • ω + Bi • η))
    (second : C • ω' + D • η' = ν • (Ci • ω + Di • η) + μ • (Ai • ω + Bi • η)) :
    !![l,μ;0,ν] * !![A,C;B,D] = !![Ai,Ci;Bi,Di] * !![l,μ;0,ν] := by
  rw [hω,hη] at first second
  have e₁ : (l*A + μ*B) • ω + (ν*B) • η = (Ai*l) • ω + (Bi*l) • η := by
    calc
      _ = A • (l • ω) + B • (ν • η + μ • ω) := by module
      _ = _ := first.trans (by module)
  have e₂ : (l*C + μ*D) • ω + (ν*D) • η = (Ai*μ + Ci*ν) • ω + (Bi*μ + Di*ν) • η := by
    calc
      _ = C • (l • ω) + D • (ν • η + μ • ω) := by module
      _ = _ := second.trans (by module)
  obtain ⟨p,q⟩ := rational_forms_coefficients hi e₁
  obtain ⟨r,s⟩ := rational_forms_coefficients hi e₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,p,q,r,s]

end Q484.Signed
