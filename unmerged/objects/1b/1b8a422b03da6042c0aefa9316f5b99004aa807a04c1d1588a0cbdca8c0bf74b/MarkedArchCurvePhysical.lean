import Q484.HeightFull.MarkedPhysicalCurveReceive
import Q484.HeightFull.MarkedCurveBudget
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField Q484.Local Q484.AddChange Module
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L I : Type} [Field L] [NumberField L] [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    (g₂ g₃ : L)

theorem markedArchCurvePhysical (u t : ∀ i, K i → L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (r : ℝ), 0 ≤ r →
    ∀ (τ : F →+* ℂ) (m N : ℕ) (Q : I → Point ((markedShort g₂ g₃).baseChange F))
      (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F)) (B : I → F) (c : ∀ i, K i → F),
    Good Q P → (∀ i j, (2:ℕ) • P i j ≠ 0) →
    (∀ i j, markedX (P i j) = algebraMap L F (u i j)) →
    (∀ i j, markedY (P i j) = algebraMap L F (t i j)) →
    (∀ i, ‖τ (markedX (Q i))‖ ≤ Real.exp r) →
    (∀ i j, ‖τ (markedX (Q i + P i j))‖ ≤ Real.exp r) →
    (∀ i j, ‖τ (markedX (Q i - P i j))‖ ≤ Real.exp r) →
    ∀ z, markedCurveOutputs (gridPhysical (markedShort g₂ g₃) m N Q P B c) z → ‖τ z‖ ≤ Real.exp (4*(C+r)) := by
  obtain ⟨_,C,_,hC,bound⟩ := markedCurveBudget (fun _ => g₂) (fun _ => g₃) u t
  refine ⟨C,hC,?_⟩
  intro F _ _ _ r hr τ m N Q P B c good hn hu ht hq plus minus
  let v := InfinitePlace.mk τ
  let a := gridPhysical (markedShort g₂ g₃) m N Q P B c
  obtain ⟨hw,ha,h,k,hx,hd,ep,em⟩ := markedPhysicalGeometry g₂ g₃ m N Q P B c u t good hn hu ht
  change ∀ i j, a.U i j = algebraMap L F (u i j) at ha
  have eq := MarkedCurveEquations.ofPointsMap a (fun _ => g₂) (fun _ => g₃) u t ha h k hx hd
  apply eq.infinite v _ (add_nonneg hC hr)
  apply (bound F a _ _ ha).2.1 v r hr
  rw [← ep, ← em]
  intro z hz
  rcases hz with ⟨i,rfl⟩|⟨i,j,rfl|rfl⟩
  · exact (hw i) ▸ hq i
  · exact plus i j
  · exact minus i j
#print axioms markedArchCurvePhysical
end Q484.HeightFull
