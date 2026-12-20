import Q484.SignedFull.DirectPsiRawManyPhysical
import Q484.HeightFull.ChosenManyActualMap
import Q484.SignedFull.DirectPsiRawPhysical
import Q484.SignedFull.DirectPsiRawManyField

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull Matrix
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : I → PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000




variable [CompleteSpace K] [IsUltrametricDist K]

def chosenManyActualReceived (v : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : I → PowerSeries F) (y : I → Fin 3 → K) :
    PsiGenerator I J → MvPowerSeries (Fin d) K :=
  let w := fun i => chosenActualMoving σ n (g₂ (.inl i)) v z y i
  psiReceived (chosenManyActualMap x σ n g₂ v z c) w
    (fun j sign => chosenActualCorrection x σ n (g₂ (.inl (row j))) v z c col j (S (row j)) sign (w (row j)))
    (fun j => (w (row j) 1 - MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹)

open MvPowerSeries

theorem chosenManyPhysicalGenerators_eq {M r : ℝ} (hm : 0 < M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    let v := fun j l => shearMatrix row col z l (e j)
    (∀ b, let φ := chosenActualMap x σ n (g₂ (.inl (row b))) v z c
          let w := chosenActualMoving σ n (g₂ (.inl (row b))) v z y
          ‖constantCoeff (chosenTorusLinear φ n b + chosenHValue φ (g₂ (.inl (row b))) (w (row b)) (col b))‖ ≤ M) →
    chosenManyActualReceived x σ n g₂ v z c row col S y =
      chosenManyPhysicalGenerators x σ n g₂ z c row col S y e := by
  intro v h
  funext g
  rcases g with ((a | (⟨i|i,r⟩ | ⟨j,b⟩)) | j)
  · simp only [chosenManyActualReceived,psiReceived,chosenManyActualMap_X,chosenManyPowerChart,
      chosenManyPhysicalGenerators,Function.comp_apply,v,chosenScalarPhysical σ n z row col e]
  · simp only [chosenManyActualReceived,psiReceived,chosenManyPhysicalGenerators,v,chosenMovingPhysical]
  · simp only [chosenManyActualReceived,psiReceived,chosenManyActualMap_X,chosenManyPowerChart,
      chosenManyPhysicalGenerators,v,chosenPurePhysical,Function.comp_apply]
  · have ht := chosenTorusEnd_eq x σ n (g₂ (.inl (row j))) z c row col (S (row j)) y e j b hm hr hrm hf (h j)
    simpa only [chosenManyActualReceived,chosenActualReceived,psiReceived,chosenManyActualMap_X,
      chosenActualMap_X,chosenPowerChart,chosenManyPowerChart,chosenManyPhysicalGenerators,v] using ht
  · simp only [chosenManyActualReceived,psiReceived,chosenManyPhysicalGenerators,v,chosenMovingPhysical]
#print axioms chosenManyPhysicalGenerators_eq
end
end Q484.Signed.Direct

