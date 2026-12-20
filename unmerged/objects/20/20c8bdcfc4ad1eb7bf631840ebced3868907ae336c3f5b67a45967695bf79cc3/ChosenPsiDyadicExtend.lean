import Mathlib

namespace Q484.Signed.Direct
open MvPolynomial

variable {K F V ι : Type} [Field K] [Field F] (ρ : K →+* F)

theorem psiDyadicExtend (ii : K) (p : ι → MvPolynomial V K) {D bits : ℕ} {G : ℝ}
    (hdeg : ∀ a, (p a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:K)^bits * (p a).coeff j = (x:K)+(y:K)*ii)
    (ha : ∀ (ψ : K →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G) :
    let q := fun a => MvPolynomial.map ρ (p a)
    (∀ a, (q a).totalDegree ≤ D) ∧
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (q a).coeff j = (x:F)+(y:F)*ρ ii) ∧
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((q a).coeff j)‖ ≤ Real.exp G) := by
  intro q
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold q totalDegree
    rw [support_map_of_injective _ ρ.injective]
    exact hdeg a
  · intro a j
    obtain ⟨x,y,h⟩ := hdy a j
    refine ⟨x,y,?_⟩
    simpa only [q, coeff_map, map_mul, map_add, map_pow, map_ofNat, map_intCast] using congrArg ρ h
  · intro ψ a j
    rw [show q a = MvPolynomial.map ρ (p a) from rfl,coeff_map]
    exact ha (ψ.comp ρ) a j

theorem psiDyadicExtend_stage (τ : F →+* ℂ) (ii : K) (hi : τ (ρ ii) = Complex.I)
    (p : ι → MvPolynomial V K) {D bits : ℕ} {G B : ℝ} (hg : 0 ≤ G)
    (hdeg : ∀ a, (p a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:K)^bits * (p a).coeff j = (x:K)+(y:K)*ii)
    (ha : ∀ (ψ : K →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G)
    (hD : (D:ℝ) ≤ B) (hG : G + bits*Real.log 2 ≤ B) :
    let q := fun a => MvPolynomial.map ρ (p a)
    τ (ρ ii) = Complex.I ∧ 0 ≤ G ∧ (∀ a, (q a).totalDegree ≤ D) ∧
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (q a).coeff j = (x:F)+(y:F)*ρ ii) ∧
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((q a).coeff j)‖ ≤ Real.exp G) ∧
    (D:ℝ) ≤ B ∧ G + bits*Real.log 2 ≤ B := by
  obtain ⟨hd,hy,he⟩ := psiDyadicExtend ρ ii p hdeg hdy ha
  exact ⟨hi,hg,hd,hy,he,hD,hG⟩

#print axioms psiDyadicExtend
#print axioms psiDyadicExtend_stage
end Q484.Signed.Direct
