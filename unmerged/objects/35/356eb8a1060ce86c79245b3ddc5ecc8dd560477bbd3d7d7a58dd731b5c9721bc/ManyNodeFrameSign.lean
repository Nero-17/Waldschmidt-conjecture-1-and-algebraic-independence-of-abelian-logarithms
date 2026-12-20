import Q484.JointCrystal.ManyNodeFrameAxes
import Q484.CrystalFull.TransportBoxFrameSign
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



theorem manyNodeFrameSign (hΩ : Ω.det = modeTau) :
    jetSymbol A₀ = Matrix.diagonal (fun l => if s l then (-1 : ℂ) else 1) * T₀ := by
  apply transportBoxFrameSign _ _ _ _ (manyNodeFrameAxes f Ω b γ χ q hΩ)
  apply algebraic_unit
  exact analytic_unit e Ω (pureExtend b) (centerExtend γ) (by rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne)

theorem manyNodeFrameNe (hΩ : Ω.det = modeTau) (j : PairIndex I) :
    jetSymbol A₀ ≠ T₀ := by
  intro he
  have H := manyNodeFrameAxes f Ω b γ χ q hΩ (f (.center j))
  have hu : IsUnit (A₀).det := by
    apply algebraic_unit
    exact analytic_unit e Ω (pureExtend b) (centerExtend γ) (by rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne)
  rw [← he,jetSymbol_axis _ hu] at H
  have hl := congrFun H (f (.center j))
  simp [flipLabel,columnFlip] at hl
  norm_num at hl

#print axioms manyNodeFrameSign
#print axioms manyNodeFrameNe
end
end Q484.JointCrystal
