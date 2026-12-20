import Mathlib
open scoped NumberField
namespace Q484.Height

variable {K : Type*} [Field K] (O : ValuationSubring K)
  {x y u v w m a₁ a₂ a₃ a₄ a₆ : K}

theorem valuation_quadratic {a c : K} (ha : a ∈ O) (hc : c ∈ O)
    (eq : m^2+a*m = c) : m ∈ O := by
  by_contra hm
  have hn : m ≠ 0 := fun e => hm (e.symm ▸ O.toSubring.zero_mem)
  have hi : m⁻¹ ∈ O := (O.mem_or_inv_mem m).resolve_left hm
  have h : m = c*m⁻¹-a := by
    rw [← eq]
    field_simp
    ring
  exact hm (h.symm ▸ (O.toSubring.sub_mem (O.toSubring.mul_mem hc hi) ha : c*m⁻¹-a ∈ O))

theorem valuation_regular (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O)
    (hx : x ∈ O) (hu : u ∈ O) (hw : w ∈ O) (sq : m^2+a₁*m=x+u+w+a₂) :
    m ∈ O :=
  valuation_quadratic O h₁ (O.toSubring.add_mem
    (O.toSubring.add_mem (O.toSubring.add_mem hx hu) hw) h₂) sq

theorem valuation_ordinate (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O)
    (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆) (hx : x ∈ O) :
    y ∈ O := by
  let R := O.toSubring
  exact valuation_quadratic O (R.add_mem (R.mul_mem h₁ hx) h₃)
    (R.add_mem (R.add_mem (R.add_mem (R.pow_mem hx 3)
      (R.mul_mem h₂ (R.pow_mem hx 2))) (R.mul_mem h₄ hx)) h₆)
    (by rw [add_mul, ← add_assoc]; exact hP)

theorem valuation_scaled_ordinate (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O)
    (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆) (hx : x ∉ O) :
    y/x^2 ∈ O := by
  let R := O.toSubring
  have hn : x ≠ 0 := fun e => hx (e.symm ▸ R.zero_mem)
  have hi : x⁻¹ ∈ R := (O.mem_or_inv_mem x).resolve_left hx
  refine valuation_quadratic O (R.add_mem (R.mul_mem h₁ hi) (R.mul_mem h₃ (R.pow_mem hi 2)))
    (R.add_mem (R.add_mem (R.add_mem hi (R.mul_mem h₂ (R.pow_mem hi 2)))
      (R.mul_mem h₄ (R.pow_mem hi 3))) (R.mul_mem h₆ (R.pow_mem hi 4))) ?_
  field_simp
  linear_combination hP

theorem valuation_mixed (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O)
    (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hQ : v^2+a₁*u*v+a₃*v=u^3+a₂*u^2+a₄*u+a₆)
    (hx : x ∉ O) (hu : u ∈ O) (chord : m*(x-u)=y-v) :
    m-y/x ∈ O := by
  let R := O.toSubring
  have hn : x ≠ 0 := fun e => hx (e.symm ▸ R.zero_mem)
  have hd : x-u ∉ O := fun e => hx (show x ∈ R by simpa only [sub_add_cancel] using R.add_mem e hu)
  have hd' : x-u ≠ 0 := fun e => hd (e.symm ▸ R.zero_mem)
  have hi : (x-u)⁻¹ ∈ R := (O.mem_or_inv_mem _).resolve_left hd
  have hy := valuation_scaled_ordinate O h₁ h₂ h₃ h₄ h₆ hP hx
  have hv := valuation_ordinate O h₁ h₂ h₃ h₄ h₆ hQ hu
  have eq : m-y/x = u*(y/x^2)*(1+u*(x-u)⁻¹)-v*(x-u)⁻¹ := by
    rw [show m = (y-v)/(x-u) from (eq_div_iff hd').mpr chord]
    field_simp
    ring
  rw [eq]
  exact R.sub_mem (R.mul_mem (R.mul_mem hu hy) (R.add_mem R.one_mem
    (R.mul_mem hu hi))) (R.mul_mem hv hi)

theorem valuation_opposite (h₁ : a₁ ∈ O) (h₃ : a₃ ∈ O) (hx : x ∉ O)
    (neg : v = -y-a₁*x-a₃) : y/x+v/x ∈ O := by
  have hn : x ≠ 0 := fun e => hx (e.symm ▸ O.toSubring.zero_mem)
  have hi := (O.mem_or_inv_mem x).resolve_left hx
  rw [show y/x+v/x = -a₁-a₃*x⁻¹ by rw [neg]; field_simp; ring]
  exact O.toSubring.sub_mem (O.toSubring.neg_mem h₁) (O.toSubring.mul_mem h₃ hi)

theorem valuation_shift_slope {r s t : K} (h : m-r-s+t ∈ O) :
    (m+a₁/2)-(r+a₁/2)-(s+a₁/2)+(t+a₁/2) ∈ O := by
  rw [show (m+a₁/2)-(r+a₁/2)-(s+a₁/2)+(t+a₁/2) = m-r-s+t by ring]
  exact h

theorem valuation_shift_opposite [CharZero K] {r s : K} (h₁ : a₁ ∈ O) (h : r+s ∈ O) :
    (r+a₁/2)+(s+a₁/2) ∈ O := by
  rw [show (r+a₁/2)+(s+a₁/2) = r+s+a₁ by ring]
  exact O.toSubring.add_mem h h₁

theorem valuation_mixed_sum (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O)
    (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (hP : y^2+a₁*x*y+a₃*y=x^3+a₂*x^2+a₄*x+a₆)
    (hQ : v^2+a₁*u*v+a₃*v=u^3+a₂*u^2+a₄*u+a₆)
    (hx : x ∉ O) (hu : u ∈ O) (chord : m*(x-u)=y-v)
    (neg : w = -y-a₁*x-a₃) : m+w/x ∈ O := by
  have h := valuation_mixed O h₁ h₂ h₃ h₄ h₆ hP hQ hx hu chord
  have e := valuation_opposite O h₁ h₃ hx neg
  rw [show m+w/x = (m-y/x)+(y/x+w/x) by ring]
  exact O.toSubring.add_mem h e

end Q484.Height
