import Q484.HeightComplex.Unrounded
import Q484.HeightComplex.Rounded
import Q484.HeightComplex.Envelope

namespace Q484.Height
open NumberField Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2000000

/-- One polynomial family over the base field. Only the chosen embedding
approximates the character. All embeddings satisfy the coefficient bound. -/
theorem hpApproxFamily {σ I ι X F : Type} [Fintype σ] [Fintype I] [Field F] [NumberField F]
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I) (bits : ℕ)
    (P Y : ι → MvPolynomial σ ℂ) (L : ι → I → X → ℂ) (v : X → σ → ℂ)
    (M : ℕ) (f : ι → X → ℂ)
    {D d : ℕ} {H B δ W G E : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hW : 1 ≤ W) (hv : ∀ x j, ‖v x j‖ ≤ W) (hG : 0 ≤ G)
    (hL : ∀ u j x, ‖L u j x‖ ≤ B)
    (hpoly : ∀ u j, ∃ p : MvPolynomial σ ℂ, p.totalDegree ≤ D ∧ simplexMass p ≤ H ∧
      ∀ x, ‖eval (v x) p - L u j x‖ ≤ δ)
    (hp : ∀ u x, 8 * ‖eval (v x) (P u)‖ ≤ (M : ℝ))
    (hf : ∀ u x, eval (v x) (Y u) * (∏ j, L u j x) * Complex.exp (eval (v x) (P u)) = f u x)
    (hd : ∀ u, (Y u).totalDegree + Fintype.card I * D + M * (P u).totalDegree ≤ d)
    (hm : ∀ u, simplexMass (Y u) * H^Fintype.card I *
      (((M : ℝ) + 1) * (max 1 (simplexMass (P u)))^M) + 2 / (2 : ℝ)^bits ≤ Real.exp G)
    (he : ∀ u x, ‖eval (v x) (Y u)‖ * (B + δ)^Fintype.card I * ((1/2:ℝ)^M * 2) +
        ‖eval (v x) (Y u)‖ * (Fintype.card I * δ * (B + δ)^Fintype.card I) *
          ‖Complex.exp (eval (v x) (P u))‖ ≤ E) :
    ∃ q : ι → MvPolynomial σ F, (∀ u, (q u).totalDegree ≤ d) ∧
      (∀ u e, ∃ a b : ℤ, (2:F)^bits * (q u).coeff e = (a:F) + (b:F) * i) ∧
      (∀ (ψ : F →+* ℂ) u e, ‖ψ ((q u).coeff e)‖ ≤ Real.exp G) ∧
      jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) (G + bits * Real.log 2) ∧
      (∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((q u).coeff m)) ∧
      0 < (2:ℕ)^bits ∧
      (∀ u m, IsIntegral ℤ ((↑((2:ℕ)^bits) : F) * (q u).coeff m)) ∧
      ∀ u x, ‖eval (v x) (MvPolynomial.map ρ (q u)) - f u x‖ ≤
        2 / (2 : ℝ)^bits * (((d : ℝ) + 1)^Fintype.card σ * W^d) + E := by
  classical
  choose p deg mass err using fun u =>
    hpUnrounded (P u) (Y u) (L u) v M hB hδ (hL u) (hpoly u) (hp u)
  obtain ⟨q,hq,hden,ha,herr⟩ := hpRounded ρ i hi bits p v f hW hv
    (fun u => (deg u).trans (hd u))
    (fun u => (add_le_add (mass u) le_rfl).trans (hm u))
    (fun u x => by rw [← hf u x]; exact (err u x).trans (he u x))
  obtain ⟨height,clear,pos,integral⟩ := gaussianDyadic_envelope ρ i hi bits q hG hden ha
  exact ⟨q,hq,hden,ha,height,clear,pos,integral,herr⟩

#print axioms hpApproxFamily
end Q484.Height
