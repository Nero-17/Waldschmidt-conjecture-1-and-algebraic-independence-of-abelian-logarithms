import Q484.HeightFull.ChosenGeneratorODE
import Q484.HeightFull.ChosenChartUniform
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

def chosenArgumentLinear (s : Col I J) : (Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun y := chosenArguments e (φ n) hn Ω U.det hτ y s
  map_add' x y := by
    have h : (x+y) ∘ e.symm = x ∘ e.symm + y ∘ e.symm := rfl
    simp only [chosenArguments,h,map_add,Pi.add_apply]
  map_smul' c x := by
    have h : (c • x) ∘ e.symm = c • (x ∘ e.symm) := rfl
    simp only [chosenArguments,h,map_smul,Pi.smul_apply,RingHom.id_apply]

def chosenGeneratorForms : FrameForms H d where
  x := chosenArgumentLinear e φ n hn Ω U hτ .scalar
  z i := chosenArgumentLinear e φ n hn Ω U hτ (chosenAxis i 0)
  t i := chosenArgumentLinear e φ n hn Ω U hτ (chosenAxis i 1)
  γ _ _ := 0

def chosenGeneratorGamma (j : J) (b : Bool) : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  if b then chosenArgumentLinear e φ n hn Ω U hτ (.center j)
  else -chosenArgumentLinear e φ n hn Ω U hτ (.center j)

theorem chosenGeneratorChart_eq :
    chosenGeneratorChart E e φ n hn Ω U hτ =
      chosenChart (chosenGeneratorForms e φ n hn Ω U hτ) E
        (chosenGeneratorGamma e φ n hn Ω U hτ) := by
  funext y j
  rcases j with _ | (⟨i,r⟩|⟨j,b⟩)
  · rfl
  · fin_cases r <;> rfl
  · cases b <;> rfl

theorem chosenGeneratorFramesODE (hg : φ g₂ = E.g₂)
    (hs : ∀ i, E.S (chosenArguments e (φ n) hn Ω U.det hτ p (chosenAxis i 0)) ≠ 0) :
    let b := chosenChart (chosenGeneratorForms e φ n hn Ω U hτ) E (chosenGeneratorGamma e φ n hn Ω U hτ)
    let M := ω • ((markedIncrementMatrix row col z (φ n) hn Ω U hτ).submatrix e e)ᵀ
    ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • symbolDirections M i) j)
        (∑ s, (shearMatrix row col z *ᵥ (w ∘ e.symm)) s *
          eval (b (p + ∑ l, (t • w) l • symbolDirections M l))
            (MvPolynomial.map φ (chosenGeneratorField n g₂ s j))) t := by
  rw [← chosenGeneratorChart_eq]
  exact chosenGeneratorODE E e row col z φ n g₂ hn Ω U hτ p hg hs

#print axioms chosenGeneratorFramesODE
end
end Q484.HeightGrid
