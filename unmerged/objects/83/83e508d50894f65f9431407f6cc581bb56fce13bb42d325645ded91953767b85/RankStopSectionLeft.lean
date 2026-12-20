import Q484.HeightFull.RankStopTowerLeft
import Q484.HeightFull.ChosenPhysicalTransport

namespace Q484.Height.ComplexFactor
open Q484.Signed.Direct Q484.Crystal Q484.HeightGrid Q484.Readout Q484.Smooth Q484.Stopping
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.FourierCut Q484.ChartPhysical
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {I J F : Type} [Field F] {d k m N : ℕ}

def sectionMatrix (n : ℂ) (ix : Fin d ≃ Col I J) (M : Matrix (Fin d) (Fin d) ℂ) :=
  Matrix.diagonal (fun i => chosenColumnFactor n (ix i)) * M

theorem sectionTransform (n : ℂ) (ix : Fin d ≃ Col I J) (M : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) :
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    globalFullTransform (fun _ : Fin k => sectionMatrix n ix M) h =
      globalFullTransform (fun _ : Fin k => M) h := by
  intro h
  funext g
  apply Finset.sum_congr rfl
  intro v _
  simp only [h,pureCoordinates,map_prod,Function.comp_apply,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [sectionMatrix,Matrix.diagonal_mul]
  have hh (x : Col I J) : chosenColumnFactor n x * τ (direction I J F x) = τ (direction I J F x) := by
    cases x <;> simp [chosenColumnFactor,direction,rawFrame]
  rw [mul_right_comm,hh,mul_comm]

theorem sectionSample [NeZero N] (n : ℂ) (ix : Fin d ≃ Col I J) (M : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) :
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    (∀ [Fintype S], sampledBounds (globalFullTransform (fun _ : Fin k => M) h) m k N S) →
    ∀ [Fintype S], sampledBounds (globalFullTransform (fun _ : Fin k => sectionMatrix n ix M) h) m k N S := by
  intro h hs inst
  rw [sectionTransform n ix M τ]
  exact hs

theorem sectionMode [NeZero N] (n : ℂ) (ix : Fin d ≃ Col I J) (M : Matrix (Fin d) (Fin d) ℂ)
    (u : BoundedFrequency d m) (y : Fin d → ZMod N) (j : Fin d → ℕ) :
    hpMode (sectionMatrix n ix M) u y j =
      (∏ i, chosenColumnFactor n (ix i) ^ j i) * hpMode M u y j := by
  unfold hpMode sectionMatrix
  rw [← Matrix.mulVec_mulVec, mul_left_comm (∏ i, chosenColumnFactor n (ix i) ^ j i),
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal, mul_pow,mul_div_assoc]

#print axioms sectionSample
#print axioms sectionMode
end
end Q484.Height.ComplexFactor
