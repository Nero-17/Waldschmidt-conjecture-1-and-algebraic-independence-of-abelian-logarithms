import Q484.Mixed.MixedPeriodSelection
import Q484.Mixed.MixedClosurePoint

namespace Q484.Mixed
open Matrix Q484.Readout Q484.Geometry MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 600000

theorem mixed_period_marked {I T V : Type} [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] [AddCommGroup V] [Module ℂ V]
    (frame : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) (y : V) (w : T → ℂ) :
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let U := τ • period (T := T) (periodMatrix frame t)⁻¹ τ⁻¹
    U *ᵥ Sum.elim (t y) w = τ • Sum.elim (frame.symm y) (complexTorusFrame.symm w) := by
  intro τ U
  have ht : τ ≠ 0 := complexTorusPeriod_ne
  unfold U
  rw [period_U _ _ ht]
  ext i
  cases i with
  | inl i =>
    simpa only [scaledPeriod, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply]
      using congrFun (scaledPeriod_marked frame t τ y) i
  | inr i =>
    change _ = τ * (w i / τ)
    rw [mul_div_cancel₀ _ ht]
    simpa only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      using congrFun (Matrix.one_mulVec w) i

theorem mixed_closure_base {K L I T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [Algebra K L] [CharZero L] [IsUltrametricDist L]
    [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    [IsScalarTower ℚ ℚ_[p] L] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (c : E.parameters I)
    (l : E.points →+ (I → L)) (hl : E.normalizedLog p c l)
    (g : Kˣ →* Multiplicative L) (hg : NormalizedLog p (algebraMap K L) g)
    (R : E.points × Additive (T → Kˣ)) :
    ∀ i, Sum.elim (l R.1) (fun j => (g (R.2.toMul j)).toAdd) i ∈
      closure (Set.range (IsScalarTower.toAlgHom ℚ K L)) := by
  let σ := Algebra.ofId K L
  have hc : IsClosed ((closureField σ).toSubfield : Set L) := isClosed_closure
  have hw := hg.mem_closed_subfield (closureField σ).toSubfield hc
    (fun a => (closureField σ).algebraMap_mem a)
  rintro (i | j)
  · exact normalizedLog_mem_closure E p c l hl R.1 i
  · exact hw (R.2.toMul j)

#print axioms mixed_period_marked
#print axioms mixed_closure_base
end Q484.Mixed
