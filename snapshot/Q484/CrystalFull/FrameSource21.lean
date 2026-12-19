import Q484.JointCrystal.Entry73ChartKernel19
import Q484.JointCrystal.Entry75Actual

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
open Q484.Height.ComplexFactor
variable {I K F : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Field K] [CharZero K] [Field F] [CharZero F] [Algebra F K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

set_option maxHeartbeats 1800000 in
theorem frameSource21 [IsAlgClosed K] {R : Type*} [DivisionRing R] [CharZero R]
    {G : Type*} [AddCommGroup G] (chart : WindowTowerChart G I)
    (action : CurveAction r s e f v A)
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (m : MarkIndex I J → ℂ)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ chart.Ω₀.adjugate
      (rawFrame chart.Ω₀.adjugate (manyNodeSplitB chart.Ω₀ chart.Ω₁) m))
    (x : R) (t : ℤ) (d : ℕ) (ρ : R →+* Matrix (Fin 2) (Fin 2) F) (realize : ρ x = A)
    (ns : ∀ q : ℚ, x ≠ ↑q) (ht : A.trace = (t:F)) (hdeg : A.det = (d:F)) :
    RingHom.ker (aeval (markedEntries (originalMarks l g) L⁻¹) :
      MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex I J) F} ∧
    ∀ s' : Basis (Fin 2) K N,
      (∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K)) →
      entry75SumStatement F (LinearMap.toMatrix s' s' v) (t:F) (d:F) (originalMarks l g) := by
  have hb : (L⁻¹).det = 1 := by
    simp [Matrix.det_nonsing_inv, action.realize.2.2]
  refine ⟨entry73ChartKernel19 chart a ha l g L⁻¹ hb e₀ m data, ?_⟩
  intro s' alg
  have hu : chart.Ω₀.adjugate.det ≠ 0 := by
    simpa [Matrix.det_adjugate,chart.h₀] using tau_ne
  exact entry75Actual action x t d ρ realize ns ht hdeg s' alg a ha l g e₀
    chart.Ω₀.adjugate (manyNodeSplitB chart.Ω₀ chart.Ω₁) m hu
    (manyNodeSplitB_det chart.Ω₀ chart.Ω₁ chart.h₀ chart.h₁) data

#print axioms frameSource21
end Q484.JointCrystal
