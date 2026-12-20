import Q484.HeightFull.MarkedCurveReceive
import Q484.HeightFull.MarkedPhysicalGeometry
import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.MarkedRecover
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {F L I : Type} [Field L] [Field F] [Algebra L F] [CharZero F] {K : I → Type}
    (g₂ g₃ : L)
local notation "ShortModel" => (markedShort g₂ g₃)

theorem markedPhysicalCurveReceive (m N : ℕ) (Q : I → Point ((markedShort g₂ g₃).baseChange F))
    (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F)) (B : I → F) (c : ∀ i, K i → F)
    (u t : ∀ i, K i → L)
    (good : Good Q P) (hn : ∀ i j, (2:ℕ) • P i j ≠ 0)
    (hu : ∀ i j, markedX (P i j) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (P i j) = algebraMap L F (t i j))
    {Cp : Type} [NormedField Cp] [IsUltrametricDist Cp]
    (σ : F →+* Cp) (p : ℕ) (shift : Cp) (C : ℝ) (hc : 0 ≤ C)
    (hp : (p:ℝ)^12 ≤ Real.exp C) (hs : ‖shift‖ ≤ Real.exp C)
    (fixed : ∀ j, ‖σ (algebraMap L F (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t j))‖ ≤ Real.exp C)
    (hq : ∀ i, ‖σ (markedX (Q i)) - shift‖ ≤ (p:ℝ)^12)
    (plus : ∀ i j, ‖σ (markedX (Q i + P i j)) - shift‖ ≤ (p:ℝ)^12)
    (minus : ∀ i j, ‖σ (markedX (Q i - P i j)) - shift‖ ≤ (p:ℝ)^12) :
    ∀ z, markedCurveOutputs (gridPhysical ShortModel m N Q P B c) z → ‖σ z‖ ≤ Real.exp (4*C) := by
  let a := gridPhysical ShortModel m N Q P B c
  obtain ⟨hw,ha,h,k,hx,hd,ep,em⟩ := markedPhysicalGeometry g₂ g₃ m N Q P B c u t good hn hu ht
  change ∀ i j, a.U i j = algebraMap L F (u i j) at ha
  have eq := MarkedCurveEquations.ofPointsMap a (fun _ => g₂) (fun _ => g₃) u t ha h k hx hd
  refine markedCurveReceive a _ _ _ _ _ eq σ p shift C hc hp hs ?_ ?_
  · intro j
    have two : algebraMap L F 2 = 2 := by rw [show (2:L) = 1+1 by norm_num, map_add,map_one,one_add_one_eq_two]
    have four : algebraMap L F 4 = 4 := by rw [show (4:L) = 2+2 by norm_num,map_add,two]; norm_num
    specialize fixed j
    rcases j with b | ⟨i,b⟩ | ⟨⟨i,j⟩,b⟩ <;> cases b <;>
      simpa [curveCoefficient,Function.comp,ha,two,four] using fixed
  · rw [← ep, ← em]
    intro z hz
    rcases hz with ⟨i,rfl⟩|⟨i,j,rfl|rfl⟩
    · exact (hw i) ▸ hq i
    · exact plus i j
    · exact minus i j
#print axioms markedPhysicalCurveReceive
end Q484.HeightFull


