import Mathlib

namespace Q484.JointCrystal
open Filter
open scoped Topology
variable {F k : Type*} [Field F] [Field k] [Algebra F k] [Algebra F ℂ]
    (z : ℂ) (val : k → ℂ → ℂ)
    (mul : ∀ x y, ∀ᶠ w in 𝓝[≠] z, val (x*y) w = val x w * val y w)
    (const : ∀ c : F, ∀ᶠ w in 𝓝[≠] z, val (algebraMap F k c) w = algebraMap F ℂ c)

include mul const

theorem entry75GermNonzero (x : k) (hx : x ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, val x w ≠ 0 := by
  filter_upwards [mul x x⁻¹, const 1] with w hm hc
  rw [mul_inv_cancel₀ hx] at hm
  rw [map_one,map_one] at hc
  intro hz
  rw [hc,hz,zero_mul] at hm
  exact one_ne_zero hm

theorem entry75GermFaithful (x : k) (h : ∀ᶠ w in 𝓝[≠] z, val x w = 0) : x = 0 := by
  by_contra hx
  obtain ⟨w,he,hn⟩ := (h.and (entry75GermNonzero z val mul const x hx)).exists
  exact hn he

variable {D : Type*} [AddCommGroup D] [Module k D]
    (coef : D → ℂ → ℂ) (ω : D)
    (smul : ∀ (x : k) (d : D), ∀ᶠ w in 𝓝[≠] z, coef (x • d) w = val x w * coef d w)
    (norm : ∀ᶠ w in 𝓝[≠] z, coef ω w = 1)
    (span : ∀ d : D, ∃ x : k, d = x • ω)
include smul norm span

theorem entry75GermDifferentialFaithful (d : D) (h : ∀ᶠ w in 𝓝[≠] z, coef d w = 0) : d = 0 := by
  obtain ⟨x,rfl⟩ := span d
  have hx : x = 0 := by
    apply entry75GermFaithful z val mul const
    filter_upwards [h,smul x ω,norm] with w hz hs hn
    rwa [hs,hn,mul_one] at hz
  rw [hx,zero_smul]

theorem entry75GermDifferentialFaithfulIff (zero : ∀ᶠ w in 𝓝[≠] z, coef 0 w = 0) (d : D) :
    (∀ᶠ w in 𝓝[≠] z, coef d w = 0) ↔ d = 0 := by
  refine ⟨entry75GermDifferentialFaithful z val mul const coef ω smul norm span d,?_⟩
  rintro rfl
  exact zero

#print axioms entry75GermFaithful
#print axioms entry75GermDifferentialFaithful
#print axioms entry75GermDifferentialFaithfulIff
end Q484.JointCrystal

