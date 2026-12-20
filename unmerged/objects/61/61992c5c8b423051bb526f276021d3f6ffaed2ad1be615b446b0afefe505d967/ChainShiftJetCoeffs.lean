import Q484.HeightComplex.Envelope
import Q484.HeightComplex.EnvelopeFixed

namespace Q484.HeightFull
open Q484.Local Q484.Height MvPolynomial
open scoped Classical
variable {σ L U F : Type} [Field L] [Field F] [NumberField F] [Algebra L F]

theorem chainShiftJetQ (ρ : L →+* ℂ) (imag : L) (hi : ρ imag = Complex.I)
    (bits : ℕ) (q : U → MvPolynomial σ L) {d : ℕ} {B : ℝ}
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (ha : ∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B)
    (hdy : ∀ u j, ∃ a b : ℤ, (2:L)^bits * (q u).coeff j = (a:L) + (b:L)*imag) :
    let H := Real.log (max 1 B) + bits * Real.log 2
    let r := fun u => MvPolynomial.map (algebraMap L F) (q u)
    (∀ u, (r u).totalDegree ≤ d) ∧
    jointEnvelope (K := F) (fun z => ∃ u m, (r u).coeff m = z) H ∧
    (∀ (ψ : F →+* ℂ) u m, ‖ψ ((r u).coeff m)‖ ≤ Real.exp H) ∧ 0 ≤ H := by
  intro H r
  have hlog := Real.log_nonneg (le_max_left (1:ℝ) B)
  have hb : 0 ≤ (bits:ℝ) * Real.log 2 := by positivity
  obtain ⟨hq,_,_,_,har,_⟩ := gaussianDyadic_envelope_map (F := F) ρ imag hi bits q hlog hdy
    (fun ψ u j => (ha u ψ j).trans (by
      rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
      exact le_max_right _ _))
  refine ⟨?_,hq,fun ψ u j => (har ψ u j).trans
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hb)),add_nonneg hlog hb⟩
  intro u
  unfold r MvPolynomial.totalDegree
  rw [support_map_of_injective _ (algebraMap L F).injective]
  exact hd u

#print axioms chainShiftJetQ
end Q484.HeightFull
