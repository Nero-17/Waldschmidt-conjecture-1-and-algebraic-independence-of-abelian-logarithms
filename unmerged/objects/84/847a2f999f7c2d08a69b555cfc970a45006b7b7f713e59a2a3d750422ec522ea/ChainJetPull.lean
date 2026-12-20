import Q484.SingleCrystal.ChainEventualInput
import Q484.Main.ChartLetters

namespace Q484.JointCrystal
open Q484.Arch Q484.Readout Q484.Smooth
open scoped Classical NumberField

theorem curveJetPull {F X I Y W : Type} [Field F] [NumberField F] [DecidableEq X] [DecidableEq I]
    {d : ℕ} (S : Finset (Fin d → ℕ)) (idx : Y ≃ I × ↥S) (src : I → X)
    (U : W → Matrix (X × ↥S) (X × ↥S) F)
    (jet : ∀ w, ∃ a, U w = shiftedJet S (Equiv.refl _) 1 a)
    (den : X → Ideal (𝓞 F)) (bound : W → X → (F →+* ℂ) → ℝ)
    (clear : ∀ w y z, IdealClears (den y.1) (U w y z))
    (norm : ∀ w ψ y z, ‖ψ (U w y z)‖ ≤ bound w y.1 ψ) :
    ∃ letters : W → Matrix Y Y F,
    (∀ w, ∃ a, letters w = shiftedJet S idx 1 a) ∧
    (∀ w y z, IdealClears (den (src (idx y).1)) (letters w y z)) ∧
    (∀ w ψ y z, ‖ψ (letters w y z)‖ ≤ bound w (src (idx y).1) ψ) ∧
    (∀ w y z, (idx y).1 = (idx z).1 →
      letters w y z = U w (src (idx y).1,(idx y).2) (src (idx y).1,(idx z).2)) := by
  choose coeff hcoeff using jet
  let letters := fun w => shiftedJet S idx 1 (fun i => coeff w (src i))
  have eq (w : W) (y z : Y) (h : (idx y).1 = (idx z).1) :
      letters w y z = U w (src (idx y).1,(idx y).2) (src (idx y).1,(idx z).2) := by
    simp [letters,hcoeff,shiftedJet,h]
  have zero (w : W) (y z : Y) (h : (idx y).1 ≠ (idx z).1) : letters w y z = 0 := by
    simp [letters,shiftedJet,h]
  refine ⟨letters,fun w => ⟨_,rfl⟩,?_,?_,eq⟩
  · intro w y z
    by_cases h : (idx y).1 = (idx z).1
    · rw [eq _ _ _ h]
      exact clear w (src (idx y).1,(idx y).2) (src (idx y).1,(idx z).2)
    rw [zero _ _ _ h]
    intro a _
    simp
    exact ⟨0,(map_zero _).symm⟩
  · intro w ψ y z
    by_cases h : (idx y).1 = (idx z).1
    · rw [eq _ _ _ h]
      exact norm w ψ (src (idx y).1,(idx y).2) (src (idx y).1,(idx z).2)
    rw [zero _ _ _ h,map_zero,norm_zero]
    exact (norm_nonneg _).trans (norm w ψ (src (idx y).1,(idx y).2) (src (idx y).1,(idx z).2))

#print axioms curveJetPull
end Q484.JointCrystal
