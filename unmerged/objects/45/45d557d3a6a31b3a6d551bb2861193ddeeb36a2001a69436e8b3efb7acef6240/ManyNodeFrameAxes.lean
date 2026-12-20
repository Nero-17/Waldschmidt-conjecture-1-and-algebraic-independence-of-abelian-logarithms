import Q484.JointCrystal.ManyNodeFrameAlgebraic
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)



set_option Elab.async false
set_option quotPrecheck false
open Q484.Height.MarkedProjection
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)

local notation "s" => (columnFlip ∘ f.symm)
local notation "P" => (fullPeriods f Ω b γ)


variable (χ q : ∀ i : I ⊕ (Bool × Fin 2), Labels (upperMarks (I := I)) i → ℂ)
local notation "C₀" => (manyNodeFrameCross χ q)
local notation "T₀" => (manyNodeFrameBasis f Ω b γ C₀)
local notation "A₀" => (algebraicMatrix e χ q P s)


theorem manyNodeFrameAxes (hΩ : Ω.det = modeTau) (l : Fin d) :
    A₀ *ᵥ symbolDirections T₀ l = flipLabel s (Pi.single l 1) := by
  have hdir : (T₀)ᵀ *ᵥ Pi.single l 1 = modeTau • symbolDirections T₀ l := by
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,symbolDirections,
      ← show modeTau = (2 * Real.pi * Complex.I : ℂ) from rfl,mul_div_cancel₀ _ tau_ne]
  have H := manyNodeFrameAlgebraic f Ω b γ χ q hΩ (Pi.single l 1)
  rw [hdir,Matrix.mulVec_smul] at H
  exact smul_right_injective _ tau_ne H

#print axioms manyNodeFrameAxes
end
end Q484.JointCrystal
