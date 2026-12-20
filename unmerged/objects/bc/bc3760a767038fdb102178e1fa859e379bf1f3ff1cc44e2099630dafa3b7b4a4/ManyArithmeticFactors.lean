import Q484.Spectral.ChainBound
namespace Q484.JointCrystal
open Q484.Spectral Real Polynomial
open scoped Classical

variable {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1200000 in
theorem many_arithmetic_factors
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (φ : SiteTensor s d t → ℝ)
    (χ : ExtendedTensor s d t → ℝ)
    (trivial : ∀ V, χ (extendTensor V) = φ V)
    (ψ : ((∀ i, Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) → ℂ) → ℝ)
    (σ : (((i : ExtendedSites s) → transferInput s d C H i) → ℂ) → ℝ)
    (mono : ∀ (P : ∀ i, Matrix (extendedBasis s d t i)
      (Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) ℂ) V,
      χ (contractSites P V) ≤ ψ V)
    (mult : ∀ V : Fin t × (Fin s ⊕ Bool) → ((∀ i, transferInput s d C H i) → ℂ),
      ψ (siteProduct (d := fun _ => transferInput s d C H) V) = ∏ j, σ (V j))
    (cost : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hn : ∀ j, 0 ≤ σ (chainFactor M R L j))
    (first : σ (chainFactor M R L (.inr false)) ≤ 1)
    (last : σ (chainFactor M R L (.inr true)) ≤ exp (cost s * log 2 / a))
    (step : ∀ j : Fin s, σ (chainFactor M R L (.inl j)) ≤ exp (cost j.rev.val * log 2 / a))
    {Entry : Type} (position : (∀ i, siteBasis s d t i) → Fin t → Entry)
    (f : Entry → ℂ)
    (he : ∀ y i, f (position y i) = (L * gaugeProduct (M (fun j => y (.inr j) i)) s * R)
          (y (.inl 1) i) (y (.inl 0) i)) :
    ∃ M₀ : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ,
    ∃ R₀ : Matrix (C × H) (EndIndex s d) ℂ, ∃ L₀ : Matrix (EndIndex s d) (C × H) ℂ,
      (∀ y i, f (position y i) = (L₀ * gaugeProduct (M₀ (fun j => y (.inr j) i)) s * R₀)
          (y (.inl 1) i) (y (.inl 0) i)) ∧
      φ (chainOutput M₀ R₀ L₀) ≤ exp (((t : ℝ) * ∑ i : Fin (s+1), cost i.val) * log 2 / a) := by
  refine ⟨M,R,L,he,?_⟩
  simpa using chainBound M R L φ χ trivial ψ σ mono mult cost a
    ((t : ℝ) * ∑ i : Fin (s+1), cost i.val) 0 ha hn first last step (by simp)

end Q484.JointCrystal
