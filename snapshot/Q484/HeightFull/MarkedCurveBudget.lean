import Q484.HeightFull.MarkedCurveConstants

namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2400000

variable {I L : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
  [Field L] [NumberField L]

theorem markedCurveBudget (g₂ g₃ : I → L) (u t : ∀ i, K i → L) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (a : Values (F:=F) K) (xp xm : ∀ i, K i → F),
    (∀ i j, a.U i j = algebraMap L F (u i j)) →
    let U := markedCurveInputs a (algebraMap L F ∘ g₂) (algebraMap L F ∘ g₃)
      (fun i j => algebraMap L F (t i j)) xp xm
    (∀ (v : FinitePlace F) (r : ℝ), 0 ≤ r →
      (∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) →
      ∀ z, U z → v z ≤ Real.exp (Real.log ((v (M:F))⁻¹) + r)) ∧
    (∀ (v : InfinitePlace F) (r : ℝ), 0 ≤ r →
      (∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) →
      ∀ z, U z → v z ≤ Real.exp (C + r)) ∧
    (∀ D, jointEnvelope (markedAbscissas a xp xm) D →
      jointEnvelope U (Real.log M + C + D)) := by
  obtain ⟨M,C,hM,hC,h⟩ := markedConstantsUniform (curveCoefficient g₂ g₃ u t)
  refine ⟨M,C,hM,hC,?_⟩
  intro F _ _ _ a xp xm hu U
  obtain ⟨hf,hg,hcost,hfin,hinf⟩ := h F
  let f := fun v : FinitePlace F => Real.log ((v (M:F))⁻¹)
  have fin (v : FinitePlace F) (r : ℝ) (hr : 0 ≤ r)
      (hrx : ∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) :
      ∀ z, U z → v z ≤ Real.exp (f v + r) := by
    intro z hz
    rcases curveInputsSplit a g₂ g₃ u t hu xp xm z hz with ⟨i,rfl⟩|hx
    · exact (hfin v i).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hr))
    · exact (hrx z hx).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf v)))
  have inf (v : InfinitePlace F) (r : ℝ) (hr : 0 ≤ r)
      (hrx : ∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) :
      ∀ z, U z → v z ≤ Real.exp (C + r) := by
    intro z hz
    rcases curveInputsSplit a g₂ g₃ u t hu xp xm z hz with ⟨i,rfl⟩|hx
    · exact (hinf v i).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hr))
    · exact (hrx z hx).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hC))
  refine ⟨fin,inf,?_⟩
  rintro D ⟨l,b,hl,hb,hlx,hbx,hc⟩
  refine ⟨fun v => f v + l v,fun v => C + b v,fun v => add_nonneg (hf v) (hl v),
    fun v => add_nonneg hC (hb v),fun v => fin v _ (hl v) (hlx v),?_,?_⟩
  · intro v z hz
    rw [InfinitePlace.norm_embedding_eq]
    exact inf v _ (hb v) (fun x hx => by
      rw [← InfinitePlace.norm_embedding_eq]
      exact hbx v x hx) z hz
  · intro s
    rw [coefficientCost_add]
    exact add_le_add (hcost s) (hc s)

#print axioms markedCurveBudget
end Q484.HeightFull
