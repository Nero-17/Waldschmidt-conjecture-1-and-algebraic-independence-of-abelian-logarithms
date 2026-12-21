import Q484.HeightFull.MarkedCurveBudget
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.HeightFull
open Q484.Local Q484.Height.MarkedProjection Q484.Height NumberField WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
variable {I L : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    [Field L] [NumberField L]

theorem markedActualCurve (g₂ g₃ : I → L) (u t : ∀ i, K i → L) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (a : Values (F:=F) K)
    (hu : ∀ i j, a.U i j = algebraMap L F (u i j))
    (h : ∀ i, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (algebraMap L F (u i j)) (algebraMap L F (t i j)/2))
    (hx : ∀ i j, a.W i ≠ algebraMap L F (u i j))
    (hn : ∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0),
    let xp := fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j))
    let xm := fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))
    (∀ D, jointEnvelope (markedAbscissas a xp xm) D →
      jointEnvelope (markedCurveOutputs a) (4 * (Real.log M + C + D))) ∧
    (∀ (v : InfinitePlace F) (r : ℝ), 0 ≤ r →
      (∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) →
      ∀ z, markedCurveOutputs a z → v z ≤ Real.exp (4*(C+r))) ∧
    ∀ (v : FinitePlace F) (r : ℝ), 0 ≤ r →
      (∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) →
      (∀ z, markedCurveOutputs a z → v z ≤ Real.exp (4*(Real.log ((v (M:F))⁻¹)+r))) ∧
      ∀ {Cp : Type} [NormedField Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
        (σ : F →+* Cp) (s : ℝ), 0 ≤ s → (∀ z, v z ^ s = ‖σ z‖) →
        ∀ z, markedCurveOutputs a z → ‖σ z‖ ≤ Real.exp (4*(Real.log (‖(M:ℚ_[q])‖⁻¹)+r*s)) := by
  obtain ⟨M,C,hM,hC,all⟩ := markedCurveBudget g₂ g₃ u t
  refine ⟨M,C,hM,hC,?_⟩
  intro F _ _ _ a hu h k hx hn xp xm
  have eq := MarkedCurveEquations.ofPointsMap a g₂ g₃ u t hu h k hx hn
  obtain ⟨fin,arch,rows⟩ := all F a xp xm hu
  refine ⟨fun D hb => eq.envelope (rows D hb),?_,?_⟩
  · intro v r hr hv
    exact eq.infinite v _ (add_nonneg hC hr) (arch v r hr hv)
  intro v r hr hv
  have hf := eq.finite v _ (add_nonneg (Q484.AddChange.integerLog_nonneg M v) hr)
    (fin v r hr hv)
  refine ⟨hf,?_⟩
  intro Cp _ q _ _ σ s hs hσ z hz
  rw [← hσ]
  refine (Real.rpow_le_rpow (NonnegHomClass.apply_nonneg v _) (hf z hz) hs).trans ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_assoc, add_mul,
    integerLog_receive q M hM v σ s hσ]

#print axioms markedActualCurve
end Q484.HeightFull
