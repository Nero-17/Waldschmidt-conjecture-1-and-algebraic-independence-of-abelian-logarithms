import Q484.JointCrystal.ManyNodeSplitMap
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (c : Cross I (PairIndex I) ℂ)



theorem manyNodeSplitB_det (h₀ : Ω₀.det = modeTau) (hΩ : Ω.det = modeTau) :
    (manyNodeSplitB Ω₀ Ω).det = 1 := by
  have hh := congrArg Matrix.det (manyNodeSplitMul Ω₀ Ω h₀)
  rw [Matrix.det_mul] at hh
  have ht : modeTau * (manyNodeSplitB Ω₀ Ω).det = modeTau := by
    simpa [Matrix.det_adjugate,h₀,hΩ] using hh
  exact mul_left_cancel₀ tau_ne (ht.trans (mul_one _).symm)

theorem manyNodeSplitBasis_unit (h₀ : Ω₀.det = modeTau) (hΩ : Ω.det = modeTau) :
    IsUnit (manyNodeSplitBasis f Ω₀ Ω b γ c).det := by
  apply curveBoxBasis_unit
  · simpa [Matrix.det_adjugate,h₀] using tau_ne
  · rw [manyNodeSplitB_det Ω₀ Ω h₀ hΩ]
    exact one_ne_zero

#print axioms manyNodeSplitBasis_unit
end
end Q484.JointCrystal
