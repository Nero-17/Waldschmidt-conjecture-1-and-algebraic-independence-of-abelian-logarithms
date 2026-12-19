import Q484.JointCrystal.PairWindowNormN7
import Q484.JointCrystal.PairRealDyadicN7
import Q484.Smooth.FourierRowBound

namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.FourierCut Matrix

theorem pairRealDirectionN7 {d m H J L n : ℕ} {uMax P P' Rs T : ℝ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hm : L ≤ m^2)
    (hu : (d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
      J * Real.log (1 + fourierRowBound (symbolDirections M) * (m:ℝ)^2) ≤ uMax)
    (budget : (n:ℝ) * uMax ≤ P' * Real.log 2) :
    let v := symbolDirections M
    let C := fourierRowBound v
    (∀ t : Fin d → ℤ, complexSymbol v axisFrequency t = M *ᵥ (fun i => (t i : ℂ))) ∧
    0 ≤ C ∧ (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) ∧
    (2 * (m:ℝ)^2 + 1)^d * 2^H ≤ Real.exp uMax ∧
    ((2 * (m:ℝ)^2 + 1)^d * 2^H) * (1 + C * L)^J ≤ Real.exp uMax ∧
    0 ≤ (2:ℝ)^P' ∧ Real.exp uMax ^ n ≤ (2:ℝ)^P' ∧
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ (2:ℝ)^(-(P * Rs ^ T)) ∧
      ∀ b : ℕ, ⌈P * Rs ^ T⌉₊ ≤ b → (1 / 2 : ℝ)^b ≤ ε := by
  obtain ⟨hC, hv⟩ := fourierRowBound_spec (symbolDirections M)
  obtain ⟨hmass, hB⟩ := pairWindowNormN7 hC.le hm hu
  exact ⟨symbolDirections_mulVec M, hC.le, hv, hmass, hB,
    pairRealDyadicN7 (P := P) (Rs := Rs) (T := T) budget⟩

#print axioms pairRealDirectionN7
end Q484.JointCrystal
