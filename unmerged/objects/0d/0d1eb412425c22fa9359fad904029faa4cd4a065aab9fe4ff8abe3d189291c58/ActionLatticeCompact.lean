import Q484.HeightFull.DivisionDistributionDomain
import Q484.HeightFull.SigmaPeriods

namespace Q484.Height

theorem action_lattice_compact (Λ : ℤ × ℤ →+ ℂ)
    (hind : (Λ (1,0)).re * (Λ (0,1)).im - (Λ (1,0)).im * (Λ (0,1)).re ≠ 0) :
    ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + Λ a := by
  apply compact_period_domain
  intro z
  refine ⟨(z.re * (Λ (0,1)).im - z.im * (Λ (0,1)).re) /
    ((Λ (1,0)).re * (Λ (0,1)).im - (Λ (1,0)).im * (Λ (0,1)).re),
    ((Λ (1,0)).re * z.im - (Λ (1,0)).im * z.re) /
    ((Λ (1,0)).re * (Λ (0,1)).im - (Λ (1,0)).im * (Λ (0,1)).re), ?_⟩
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hind] <;> ring

#print axioms action_lattice_compact
end Q484.Height

