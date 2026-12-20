import Q484.HeightFull.GridManyPhysicalValues
import Q484.HeightFull.MarkedPhysicalCurveFinite
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField Q484.Local Q484.AddChange Module
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L I : Type} [Field L] [NumberField L] [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    (g₂ g₃ : I → L)

theorem psiManyPhysicalCurveFinite (u t : ∀ i, K i → L) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (r : FinitePlace F → ℝ) (R : ℝ), (∀ v, 0 ≤ r v) →
      (∀ s, coefficientCost s r (fun _ => 0) ≤ R) →
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ 4*(Real.log M + R)) ∧
    ∀ (v : FinitePlace F) (m N : ℕ) (Q : ∀ i, Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
      (P : ∀ i, K i → Point ((markedShort (g₂ i) (g₃ i)).baseChange F)) (B : I → F) (c : ∀ i, K i → F),
    (∀ i, Q i ≠ 0 ∧ ∀ j, Q i ≠ P i j ∧ Q i ≠ -P i j) → (∀ i j, (2:ℕ) • P i j ≠ 0) →
    (∀ i j, markedX (P i j) = algebraMap L F (u i j)) →
    (∀ i j, markedY (P i j) = algebraMap L F (t i j)) →
    (∀ i, v (markedX (Q i)) ≤ Real.exp (r v)) →
    (∀ i j, v (markedX (Q i + P i j)) ≤ Real.exp (r v)) →
    (∀ i j, v (markedX (Q i - P i j)) ≤ Real.exp (r v)) →
    ∀ z, markedCurveOutputs (gridManyPhysical (fun i => markedShort (g₂ i) (g₃ i)) m N Q P B c) z → v z ≤ Real.exp (g v) := by
  obtain ⟨M,_,hM,_,bound⟩ := markedCurveBudget g₂ g₃ u t
  refine ⟨M,hM,?_⟩
  intro F _ _ _ r R hr cost
  let f := fun v : FinitePlace F => Real.log ((v (M:F))⁻¹)
  have hf : ∀ v, 0 ≤ f v := integerLog_nonneg _
  have cf : ∀ s, coefficientCost s f (fun _ => 0) ≤ Real.log M := by
    intro s
    simpa [coefficientCost,f] using integerCost_le (F:=F) M hM s
  refine ⟨fun v => 4*(f v+r v),fun v => mul_nonneg (by norm_num) (add_nonneg (hf v) (hr v)),?_,?_⟩
  · intro s
    have add : coefficientCost s (fun v => f v + r v) (fun _ => 0) ≤ Real.log M + R := by
      simpa only [coefficientCost_add,add_zero] using
        (show coefficientCost s (fun v => f v + r v) (fun _ => 0 + 0) ≤ _ from by
          rw [coefficientCost_add]; exact add_le_add (cf s) (cost s))
    unfold coefficientCost at add ⊢
    simp only [mul_zero,Finset.sum_const_zero,add_zero,mul_div_assoc,← Finset.mul_sum]
    simp only [mul_zero,Finset.sum_const_zero,add_zero] at add
    exact mul_le_mul_of_nonneg_left add (by norm_num)
  intro v m N Q P B c good hn hu ht hq plus minus
  let a := gridManyPhysical (fun i => markedShort (g₂ i) (g₃ i)) m N Q P B c
  have geom (i : I) := markedPhysicalGeometry (K:=fun _ : Unit => K i) (g₂ i) (g₃ i) m N
    (fun _ => Q i) (fun _ => P i) (fun _ => B i) (fun _ => c i) (fun _ => u i) (fun _ => t i)
    (fun _ => good i) (fun _ => hn i) (fun _ => hu i) (fun _ => ht i)
  have hw (i : I) : markedX (Q i) = a.W i := (geom i).1 ()
  have ha (i : I) (j : K i) : a.U i j = algebraMap L F (u i j) := (geom i).2.1 () j
  choose h k hx hd ep em using fun i => (geom i).2.2
  have eq := MarkedCurveEquations.ofPointsMap a g₂ g₃ u t ha (fun i => h i ()) (fun i => k i ())
    (fun i => hx i ()) (fun i => hd i ())
  apply eq.finite v _ (add_nonneg (hf v) (hr v))
  apply (bound F a _ _ ha).1 v _ (hr v)

  intro z hz
  rcases hz with ⟨i,rfl⟩|⟨i,j,rfl|rfl⟩
  · exact (hw i) ▸ hq i
  · exact le_trans (le_of_eq (congrArg (fun z : F => v z) (congrFun (congrFun (ep i) ()) j)).symm) (plus i j)
  · exact le_trans (le_of_eq (congrArg (fun z : F => v z) (congrFun (congrFun (em i) ()) j)).symm) (minus i j)
#print axioms psiManyPhysicalCurveFinite
end Q484.HeightFull


