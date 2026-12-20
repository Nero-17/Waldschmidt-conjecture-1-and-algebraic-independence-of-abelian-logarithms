import Q484.HeightFull.ChosenGeneratorFrames
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut Filter Topology Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I J F : Type} [Field F] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} (E : EllipticChart H)
    {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I) (z : MarkParam I J → ℂ)
    (φ : F →+* ℂ) (n g₂ : F) (hn : φ n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (p : Fin d → ℂ)
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

theorem chosenGeneratorSamples {A : Type} [AddCommGroup A] (expE : (ℂ × ℂ) →+ A) :
    let f := chosenGeneratorForms (H:=H) e φ n hn Ω U hτ
    let γ := chosenGeneratorGamma e φ n hn Ω U hτ
    (f.x p, fun i => expE (f.z (.inl i) p, f.t (.inl i) p),
      fun j => Complex.exp (γ j true p),
      fun k => expE (f.z (.inr k) p, f.t (.inr k) p)) =
    complexSampleArguments Ω U.det expE ((normalizedEquiv (φ n) hn).symm (p ∘ e.symm)) := by
  intro f γ
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext k
  cases k <;> rfl

#print axioms chosenGeneratorSamples
end
end Q484.HeightGrid
