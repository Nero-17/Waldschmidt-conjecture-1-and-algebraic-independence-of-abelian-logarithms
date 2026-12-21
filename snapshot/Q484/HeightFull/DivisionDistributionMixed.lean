import Q484.HeightFull.DivisionDistributionBall
import Q484.HeightFull.ValuationSlope

namespace Q484.Height
variable {K E G : Type} [Field K] [AddCommGroup E] [AddCommGroup G]
  (O : ValuationSubring K) {a₁ a₂ a₃ a₄ a₆ : K}

set_option maxHeartbeats 800000 in
theorem valuation_mixed_x {x y u v w m : K}
    (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O) (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hQ : v^2+a₁*u*v+a₃*v=u^3+a₂*u^2+a₄*u+a₆)
    (hx : x ∉ O) (hu : u ∈ O) (chord : m*(x-u)=y-v)
    (sq : m^2+a₁*m=x+u+w+a₂) : w ∈ O := by
  let R := O.toSubring
  have hn : x ≠ 0 := fun e => hx (e.symm ▸ R.zero_mem)
  have hd : x-u ∉ O := fun e => hx (show x ∈ R by simpa only [sub_add_cancel] using R.add_mem e hu)
  have hd' : x-u ≠ 0 := fun e => hd (e.symm ▸ R.zero_mem)
  have hi : x⁻¹ ∈ R := (O.mem_or_inv_mem _).resolve_left hx
  have hj : (x-u)⁻¹ ∈ R := (O.mem_or_inv_mem _).resolve_left hd
  have hy := valuation_scaled_ordinate O h₁ h₂ h₃ h₄ h₆ hP hx
  have hv := valuation_ordinate O h₁ h₂ h₃ h₄ h₆ hQ hu
  have e : (x-u)^2*w = x^2*u+x*u^2+2*a₂*x*u+a₄*(x+u)+2*a₆-
      a₁*(x*v+u*y)-a₃*(y+v)-2*y*v := by
    calc
      _ = (m*(x-u))^2+a₁*(m*(x-u))*(x-u)-(x+u+a₂)*(x-u)^2 := by
        linear_combination -(x-u)^2*sq
      _ = _ := by rw [chord]; linear_combination hP + hQ
  have eq : w = (1+u*(x-u)⁻¹)^2*(u+x⁻¹*u^2+2*a₂*x⁻¹*u+
      a₄*(x⁻¹+u*(x⁻¹)^2)+2*a₆*(x⁻¹)^2-a₁*(x⁻¹*v+u*(y/x^2))-
      a₃*(y/x^2+v*(x⁻¹)^2)-2*(y/x^2)*v) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    rw [e]
    field_simp
    ring
  rw [eq]
  have ht : (2:K) ∈ R := by simpa using R.add_mem R.one_mem R.one_mem
  exact R.mul_mem (R.pow_mem (R.add_mem R.one_mem (R.mul_mem hu hj)) 2)
    (R.sub_mem (R.sub_mem (R.sub_mem (R.add_mem (R.add_mem (R.add_mem
      (R.add_mem hu (R.mul_mem hi (R.pow_mem hu 2))) (R.mul_mem (R.mul_mem (R.mul_mem ht h₂) hi) hu))
      (R.mul_mem h₄ (R.add_mem hi (R.mul_mem hu (R.pow_mem hi 2)))))
      (R.mul_mem (R.mul_mem ht h₆) (R.pow_mem hi 2)))
      (R.mul_mem h₁ (R.add_mem (R.mul_mem hi hv) (R.mul_mem hu hy))))
      (R.mul_mem h₃ (R.add_mem hy (R.mul_mem hv (R.pow_mem hi 2)))))
      (R.mul_mem (R.mul_mem ht hy) hv))

theorem formal_slope_chart
    (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O) (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (π : E →+ G) (onto : Function.Surjective π)
    (b : E → K) (m : G → G → K) (c : K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + c))
    (x y : G → K)
    (eqn : ∀ a, a ≠ 0 → (y a)^2+a₁*x a*y a+a₃*y a=(x a)^3+a₂*(x a)^2+a₄*x a+a₆)
    (xneg : ∀ a, a ≠ 0 → x (-a) = x a)
    (chord : ∀ a d, a ≠ 0 → d ≠ 0 → x a ≠ x d → m a d*(x a-x d)=y a-y d)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+a₁*m a d=x a+x d+x (a+d)+a₂)
    {s : G} (hs : s ≠ 0) (xs : x s ∈ O) {p q : G}
    (hp : x p ∉ O) (hq : x q ∉ O) (hr : x (p+q) ∉ O)
    (np : p ≠ 0) (nq : q ≠ 0) (nr : p+q ≠ 0) :
    m p q - y p/x p - y q/x q + y (p+q)/x (p+q) ∈ O := by
  have mix {a d : G} (na : a ≠ 0) (nd : d ≠ 0) (ha : x a ∉ O) (hd : x d ∈ O) :
      a+d ≠ 0 ∧ x (a+d) ∈ O ∧ m a d - y a/x a ∈ O := by
    have nx : x a ≠ x d := fun he => ha (he.symm ▸ hd)
    have nz : a+d ≠ 0 := by
      intro he
      exact nx (by rw [eq_neg_of_add_eq_zero_left he,xneg d nd])
    have h := chord a d na nd nx
    exact ⟨nz, valuation_mixed_x O h₁ h₂ h₃ h₄ h₆ (eqn a na) (eqn d nd) ha hd h (sq a d na nd nz),
      valuation_mixed O h₁ h₂ h₃ h₄ h₆ (eqn a na) (eqn d nd) ha hd h⟩
  obtain ⟨nqs,xqs,e₁⟩ := mix nq hs hq xs
  obtain ⟨nrs,_,e₃⟩ := mix nr hs hr xs
  have e₂ := (mix np nqs hp xqs).2.2
  rw [slope_associativity π onto b m c law np nq hs nr nqs nrs]
  change _ ∈ O.toSubring
  convert O.toSubring.sub_mem (O.toSubring.add_mem e₁ e₂) e₃ using 1
  ring

end Q484.Height
