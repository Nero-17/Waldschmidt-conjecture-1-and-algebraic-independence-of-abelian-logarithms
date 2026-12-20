import Q484.JointCrystal.Entry75GermFaithful

namespace Q484.JointCrystal
open Filter
open scoped Topology
variable {F k : Type*} [Field F] [Field k] [Algebra F k] [Algebra F ℂ]
    (z : ℂ) (val : k → ℂ → ℂ)
    (mul : ∀ x y, ∀ᶠ w in 𝓝[≠] z, val (x*y) w = val x w * val y w)
    (const : ∀ c : F, ∀ᶠ w in 𝓝[≠] z, val (algebraMap F k c) w = algebraMap F ℂ c)
    {M : Type*} [AddCommGroup M] [Module k M]
    (coef : M → ℂ → ℂ) (ω : M)
    (smul : ∀ (x : k) (d : M), ∀ᶠ w in 𝓝[≠] z, coef (x • d) w = val x w * coef d w)
    (norm : ∀ᶠ w in 𝓝[≠] z, coef ω w = 1)
    (span : ∀ d : M, ∃ x : k, d = x • ω)
    (D : k → M)
    (der : ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (D x) w = deriv (val x) w)

include mul const smul norm span der

theorem entry75GermConstantD (x : k) (t : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] z, val x w = t) : D x = 0 := by
  apply entry75GermDifferentialFaithful z val mul const coef ω smul norm span
  obtain ⟨U,openU,hz,hU⟩ := mem_nhdsWithin.mp h
  filter_upwards [der x, mem_nhdsWithin_of_mem_nhds (openU.mem_nhds hz),self_mem_nhdsWithin]
    with w hd hw hn
  have he : val x =ᶠ[𝓝 w] fun _ => t := by
    filter_upwards [openU.mem_nhds hw,isClosed_singleton.isOpen_compl.mem_nhds hn]
      with v hv hvn
    exact hU ⟨hv,hvn⟩
  rw [hd,he.deriv_eq,deriv_const]

theorem entry75GermConstant (constants : ∀ x, D x = 0 → ∃ c : F, algebraMap F k c = x)
    (x : k) (t : ℂ) (h : ∀ᶠ w in 𝓝[≠] z, val x w = t) :
    ∃ c : F, algebraMap F ℂ c = t := by
  obtain ⟨c,rfl⟩ := constants x (entry75GermConstantD z val mul const coef ω smul norm span D der x t h)
  obtain ⟨w,hw,hc⟩ := (h.and (const c)).exists
  exact ⟨c,hc.symm.trans hw⟩

#print axioms entry75GermConstantD
#print axioms entry75GermConstant
end Q484.JointCrystal

