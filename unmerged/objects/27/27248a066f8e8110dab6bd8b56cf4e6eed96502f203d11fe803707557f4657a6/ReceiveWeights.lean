import Q484.QuantFull.PureSourcePhase
import Q484.MixedFull.MarkedWeightArch

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Main

theorem receiveWeights {n l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (m : ℕ) :
    let A₁ := (Fintype.card T : ℝ) * m
    let χ := fun u : BoundedFrequency l m => sourceTorusFreq ιe u
    let weights := fun u => gridWeight ιe (χ u)
    (∀ u i, |(weights u i : ℝ)| ≤ A₁) ∧ (∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A₁) := by
  intro A₁ χ weights
  have hχ (u : BoundedFrequency l m) : (∑ i, |(χ u i : ℝ)|) ≤ A₁ :=
    sourceTorusFreqBudget ιe u
  exact ⟨fun u i => (gridWeightAbs ιe (χ u) i).trans (hχ u), hχ⟩

#print axioms receiveWeights

end Q484.QuantTheta
