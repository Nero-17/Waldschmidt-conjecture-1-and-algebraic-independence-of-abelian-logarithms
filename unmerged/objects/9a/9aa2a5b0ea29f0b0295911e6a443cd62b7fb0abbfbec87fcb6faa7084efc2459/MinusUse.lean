import Q484.Unnumbered20.MinusLog
import Q484.Unnumbered.RectOperator

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Real
local notation "Idx" => Fin 3 × Fin 3

theorem minusUse (n : ℕ) (hn : 0 < n) :
    ∃ b : ℂ, Complex.exp b = (-2 : ℂ)^n ∧ b.im ≠ 0 ∧ ∀ (τ : ℂ) (d : ℕ),
    ∃ K : ℝ, 0 < K ∧ ∀ {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N)
      (H : ℤ) [Fintype (rectSubgroup hm H)], 1 ≤ log m → N ≤ m^d →
      let h := fun i : Idx => sepZ τ b i.1 i.2
      let S := rectSubgroup hm H
      let A := sampleJets (latticePair S) (latticeNode h) m
      ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * A = 1 ∧ A * T = 1 ∧
        ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ Real.exp (K * (m * log m)) ∧
        ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ Real.exp (K * (m * log m)) := by
  obtain ⟨b, he, hb⟩ := minusLog n hn
  exact ⟨b, he, hb, fun τ d => rectOperator τ b hb d⟩

#print axioms minusUse
end Q484.Unnumbered20
