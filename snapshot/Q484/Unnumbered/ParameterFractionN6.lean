import Mathlib
namespace Q484.Unnumbered
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

private theorem two_coordinates (t w : R) (f : MvPolynomial (Fin 2) K) :
    ∃ r s : R, aeval ![t,w] f = algebraMap K R (eval 0 f) + r*t + s*w := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [map_add, ha, hc, map_add, map_add]
    ring
  | mul_X p i _ =>
    fin_cases i
    · exact ⟨aeval ![t,w] p,0,by simp⟩
    · exact ⟨0,aeval ![t,w] p,by simp⟩

theorem parameter_fraction (t w : R)
    (frac : ∀ a : R, ∃ f g : MvPolynomial (Fin 2) K,
      eval 0 g ≠ 0 ∧ a * aeval ![t,w] g = aeval ![t,w] f)
    (a : R) : ∃ (c : K) (r s : R), a = algebraMap K R c + r*t + s*w := by
  obtain ⟨f,g,hg,h⟩ := frac a
  obtain ⟨r,s,hf⟩ := two_coordinates t w f
  obtain ⟨u,v,he⟩ := two_coordinates t w g
  rw [hf, he] at h
  let d := algebraMap K R (eval 0 g)⁻¹
  have hd : algebraMap K R (eval 0 g) * d = 1 := by
    unfold d
    rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  refine ⟨eval 0 f * (eval 0 g)⁻¹, (r-a*u)*d, (s-a*v)*d, ?_⟩
  rw [map_mul]
  change a = algebraMap K R (eval 0 f)*d + _ + _
  linear_combination d * h - a * hd

#print axioms parameter_fraction
end Q484.Unnumbered
