import Q484.HeightFull.ChosenLocalIdeals
import Q484.SingleCrystal.ChainNodeBounds
namespace Q484.Signed.Direct
open Q484.Height.MarkedProjection Q484.Local Q484.HeightGrid Q484.Smooth NumberField
open scoped NumberField Classical
set_option maxHeartbeats 1400000
theorem psiOrbitAwayIdeals {F I Y V : Type} [Field F] [NumberField F] {K : I → Type}
    (ok : Y → Prop) (a : Y → Values (F:=F) K) (raw : Y → V → F)
    (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (a y)) k = raw y j)
    (recv : Finset (FinitePlace F)) (keep : FinitePlace F → Y → Prop)
    (b : FinitePlace F → ℝ) (B H : ℝ)
    (height : ∀ y, jointEnvelope (fun z => ∃ j, ratio (point (ok y) (a y)) j = z) H)
    (cost : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
    (away : ∀ v ∉ recv, ∀ y, keep v y → ∀ j, v (ratio (point (ok y) (a y)) j) ≤ Real.exp (b v))
    (hb : ∀ v, 0 ≤ b v) :
    let pt := fun y => if ok y then raw y else 0
    ∃ (D : Y → Ideal (𝓞 F)) (L : Ideal (𝓞 F)), (∀ y, D y ≠ ⊥) ∧ L ≠ ⊥ ∧
      (∀ y, normalizedLogNorm (D y) ≤ H) ∧ normalizedLogNorm L ≤ B ∧
      (∀ y j, IdealClears (D y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, keep v y → emultiplicity v.maximalIdeal.asIdeal (D y) ≤
        emultiplicity v.maximalIdeal.asIdeal L) ∧
      ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) H := by
  intro pt
  have select (y : Y) (j : V) : ∃ k, ratio (point (ok y) (a y)) k = pt y j := by
    by_cases h : ok y
    · simpa only [pt,if_pos h] using sub y h j
    · exact ⟨x₀ K, by simp [pt,ratio,x₀,point,denom,h]⟩
  obtain ⟨D,L,hD,hL,nD,nL,clear,ord⟩ := chosenLocalIdeals
    (fun y z => ∃ j, ratio (point (ok y) (a y)) j = z) (fun v y => v ∉ recv ∧ keep v y)
    H B b hb cost height
    (by rintro v y ⟨hv,hy⟩ _ ⟨j,rfl⟩; exact away v hv y hy j)
  refine ⟨D,L,hD,hL,nD,nL,fun y j => clear y _ (select y j),fun v hv y hy => ord v y ⟨hv,hy⟩,?_⟩
  intro y
  refine (height y).mono ?_ le_rfl
  rintro _ ⟨j,rfl⟩
  exact select y j
#print axioms psiOrbitAwayIdeals
end Q484.Signed.Direct

