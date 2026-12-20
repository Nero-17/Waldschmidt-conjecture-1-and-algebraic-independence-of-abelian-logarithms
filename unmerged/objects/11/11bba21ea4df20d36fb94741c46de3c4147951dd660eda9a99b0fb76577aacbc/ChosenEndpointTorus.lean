import Q484.HeightFull.ChosenEndpointCenter
import Q484.HeightFull.ChosenTotalExpLinear
import Q484.HeightFull.ChosenTotalExpAdd
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull Matrix
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

open MvPowerSeries


variable [CompleteSpace K] [IsUltrametricDist K]

def chosenTorusEnd (b : J) (s : Bool) : MvPowerSeries (Fin d) K :=
  let a := chosenPhysicalCenterLog x σ n z row col e b +
    chosenPhysicalH σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row b)) (col b)
  C (σ (x (.inr (.inr (b,s))))) *
    C (hValue (PowerSeries.map σ (if s then S else S⁻¹)) (z (.inl (.inl (col b,0))))) *
      chosenTotalExpValue (if s then a else -a)

theorem chosenTorusEnd_eq (b : J) (s : Bool) {M r : ℝ} (hm : 0 < M)
    (hr : 0 ≤ r) (hrm : r*M < 1) (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    let v := fun j l => shearMatrix row col z l (e j)
    let φ := chosenActualMap x σ n g₂ v z c
    let w := chosenActualMoving σ n g₂ v z y (row b)
    ‖constantCoeff (chosenTorusLinear φ n b + chosenHValue φ g₂ w (col b))‖ ≤ M →
    chosenActualReceived x σ n g₂ v z c row col S y (.inl (.inr (.inr (b,s)))) =
      chosenTorusEnd x σ n g₂ z row col S y e b s := by
  intro v φ w h
  let L := fun j => -σ (n:F) * v j (.center b)
  let a := chosenTorusLinear φ n b + chosenHValue φ g₂ w (col b)
  have he : (∑ j, C (L j) * X j) + a = chosenPhysicalCenterLog x σ n z row col e b +
      chosenPhysicalH σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row b)) (col b) := by
    unfold a φ
    rw [← add_assoc,chosenPhysicalH_eq]
    unfold L w v
    rw [chosenCenterLog_eq,chosenMovingPhysical]
  have hs (f : Fin d → K) (d₀ : MvPowerSeries (Fin d) K) (hd : ‖constantCoeff d₀‖ ≤ M) :
      chosenTotalExpValue ((∑ j, C (f j) * X j) + d₀) = finalJetExp f * chosenTotalExpValue d₀ := by
    rw [chosenTotalExpValue_add _ _ hm (by simp; exact hm.le) hd hr hrm hf,chosenTotalExpLinear]
  simp only [chosenActualReceived,psiReceived,chosenActualCorrection,chosenTorusEnd]
  rw [chosenActualMap_X,chosenPowerChart,← he]
  cases s
  · simp only [Bool.false_eq_true,if_false]
    have hh : -((∑ j, C (L j) * X j) + a) = (∑ j, C (-L j) * X j) + -a := by
      simp only [map_neg,neg_mul,Finset.sum_neg_distrib]
      abel
    rw [hh]
    have hl : (fun j => σ (n:F) * v j (.center b)) = fun j => -L j := by
      funext j
      simp [L]
    rw [hl,hs (fun j => -L j) (-a) (by rw [map_neg,norm_neg]; exact h)]
    simp only [a,φ,w,L,Function.comp_apply]
    <;> ac_rfl
  · simp only [if_true]
    rw [hs L a h]
    simp only [a,φ,w,L,Function.comp_apply]
    <;> ac_rfl

#print axioms chosenTorusEnd_eq
end
end Q484.Signed.Direct
