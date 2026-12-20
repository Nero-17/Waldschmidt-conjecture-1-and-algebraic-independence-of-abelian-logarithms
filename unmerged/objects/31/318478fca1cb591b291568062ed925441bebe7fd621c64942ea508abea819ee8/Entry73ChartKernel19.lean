import Q484.JointCrystal.CurveJointKernel
import Q484.JointCrystal.ManyNodeSplitUnit
import Q484.SingleCrystal.ChainWindowTowerChart
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I

open Q484.Height.ComplexFactor
theorem entry73ChartKernel19 {G : Type*} [AddCommGroup G] (chart : WindowTowerChart G I) (a : ℤ) (ha : a ≠ 0)
    (l : I → Fin 2 → K) (g : J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (e₀ : ℤ) 
    (m : MarkIndex I J → ℂ) 
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) B chart.Ω₀.adjugate
      (rawFrame chart.Ω₀.adjugate (manyNodeSplitB chart.Ω₀ chart.Ω₁) m)) :
    RingHom.ker (aeval (markedEntries (originalMarks l g) B) :
      MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex I J) F} := by
  have hu : chart.Ω₀.adjugate.det ≠ 0 := by
    simpa [Matrix.det_adjugate,chart.h₀] using tau_ne
  exact curve_joint_kernel a ha l g B hb e₀ chart.Ω₀.adjugate
    (manyNodeSplitB chart.Ω₀ chart.Ω₁) m hu
    (manyNodeSplitB_det chart.Ω₀ chart.Ω₁ chart.h₀ chart.h₁) data

#print axioms entry73ChartKernel19
end Q484.JointCrystal
