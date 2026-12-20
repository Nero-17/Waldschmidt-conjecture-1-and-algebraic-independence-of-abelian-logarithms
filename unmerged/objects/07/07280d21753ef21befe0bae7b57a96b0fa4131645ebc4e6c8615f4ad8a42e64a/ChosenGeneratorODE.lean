import Q484.HeightFull.ChosenGeneratorDeriv
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut Filter Topology Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I J B F : Type} [Field F] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {H : B → Type} (E : EllipticChart H)
    {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I) (z : MarkParam I J → ℂ)
    (φ : F →+* ℂ) (n g₂ : F) (hn : φ n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (p : Fin d → ℂ)
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

def chosenGeneratorChart (y : Fin d → ℂ) : ChosenGenerator I J → ℂ :=
  chosenValues E (chosenArguments e (φ n) hn Ω U.det hτ y)

theorem chosenGeneratorODE (hg : φ g₂ = E.g₂)
    (hs : ∀ i, E.S (chosenArguments e (φ n) hn Ω U.det hτ p (chosenAxis i 0)) ≠ 0) :
    let b := chosenGeneratorChart E e φ n hn Ω U hτ
    let M := ω • ((markedIncrementMatrix row col z (φ n) hn Ω U hτ).submatrix e e)ᵀ
    ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • symbolDirections M i) j)
        (∑ s, (shearMatrix row col z *ᵥ (w ∘ e.symm)) s *
          eval (b (p + ∑ l, (t • w) l • symbolDirections M l))
            (MvPolynomial.map φ (chosenGeneratorField n g₂ s j))) t := by
  intro b M
  refine chosenPointDerivative e row col z (φ n) hn Ω U hτ p φ (chosenGeneratorField n g₂) b ?_
  intro u j
  have he (a : ℂ) : b (chosenPhysicalPoint e (φ n) hn Ω U.det hτ p (a • u)) =
      chosenValues E (chosenArguments e (φ n) hn Ω U.det hτ p + a • chosenVelocity (φ n) u) := by
    unfold b chosenGeneratorChart
    rw [chosenArguments_shift]
  simp_rw [he,chosenGeneratorField_eval,hg]
  exact chosenValues_deriv E (φ n) _ u hs j

#print axioms chosenGeneratorODE
end
end Q484.HeightGrid
