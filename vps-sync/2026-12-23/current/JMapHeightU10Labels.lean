import Mathlib
namespace Q484.OneEquation
open Matrix

/-- The orbit identity of lines 1135–1140 is an input. The labels and
the coefficient matrix at any integral node are independent of the lift. -/
theorem u10Labels {F L I J P : Type} [Field F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I]
    (σ : F →+* ℂ) (ρ : P → L →+* ℂ)
    (hOver : ∀ p, (ρ p).comp (algebraMap F L) = σ)
    (τ : ℂ) (D : Matrix I I ℂ) (K : J → Matrix I I F)
    (M : P → J → Matrix I I ℂ)
    (orbit : ∀ p j, τ • (M p j)⁻¹ =
      D * ((K j).map (algebraMap F L)).map (ρ p)) :
    (∀ p x, ρ p (algebraMap F L x) = σ x) ∧
    (∀ p j, τ • (M p j)⁻¹ = D * (K j).map σ) ∧
    (∀ p q j, τ • (M p j)⁻¹ = τ • (M q j)⁻¹) ∧
    (∀ p j (e : I → F), (τ • (M p j)⁻¹).mulVec (fun i => ρ p (algebraMap F L (e i))) =
      (D * (K j).map σ).mulVec (fun i => σ (e i))) := by
  have restrict (p : P) (x : F) : ρ p (algebraMap F L x) = σ x :=
    DFunLike.congr_fun (hOver p) x
  have common (p : P) (j : J) : τ • (M p j)⁻¹ = D * (K j).map σ := by
    rw [orbit p j]
    apply congrArg (fun B : Matrix I I ℂ => D * B)
    ext i k
    exact restrict p (K j i k)
  refine ⟨restrict,common,fun p q j => (common p j).trans (common q j).symm,?_⟩
  intro p j e
  simp only [common,restrict]
#print axioms u10Labels
end Q484.OneEquation
