import Q484.HeightFull.ChosenEndpointTorus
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

def chosenPhysicalGenerators : PsiGenerator I J → MvPowerSeries (Fin d) K
  | .inl (.inl _) => C (σ (x (.inl ()))) +
      ∑ j, C (chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) .scalar) * X j
  | .inl (.inr (.inl (.inl i,r))) => chosenPhysicalMoving σ n g₂ y e i r
  | .inl (.inr (.inl (.inr i,r))) =>
      jetAtPoint ![σ (x (.inr (.inl (.inr i,1)))),σ (x (.inr (.inl (.inr i,2)))),
        σ (x (.inr (.inl (.inr i,0))))] (σ g₂/2)
        (fun j a => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
          (chosenAxis (.inr i) a)) (![2,0,1] r)
  | .inl (.inr (.inr (b,s))) => chosenTorusEnd x σ n g₂ z row col S y e b s
  | .inr b => (chosenPhysicalMoving σ n g₂ y e (row b) 1 - C (σ (c (col b)))⁻¹)⁻¹

theorem chosenPhysicalGenerators_eq {M r : ℝ} (hm : 0 < M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    let v := fun j l => shearMatrix row col z l (e j)
    let φ := chosenActualMap x σ n g₂ v z c
    let w := chosenActualMoving σ n g₂ v z y
    (∀ b, ‖constantCoeff (chosenTorusLinear φ n b + chosenHValue φ g₂ (w (row b)) (col b))‖ ≤ M) →
    chosenActualReceived x σ n g₂ v z c row col S y =
      chosenPhysicalGenerators x σ n g₂ z c row col S y e := by
  intro v φ w h
  funext g
  rcases g with ((a | (⟨i|i,r⟩ | ⟨j,b⟩)) | j)
  · simp only [chosenActualReceived,psiReceived,chosenActualMap_X,chosenPowerChart,
      chosenPhysicalGenerators,Function.comp_apply,v,chosenScalarPhysical σ n z row col e]
  · simp only [chosenActualReceived,psiReceived,chosenPhysicalGenerators,v,chosenMovingPhysical]
  · simp only [chosenActualReceived,psiReceived,chosenActualMap_X,chosenPowerChart,
      chosenPhysicalGenerators,v,chosenPurePhysical]
  · exact chosenTorusEnd_eq x σ n g₂ z c row col S y e j b hm hr hrm hf (h j)
  · simp only [chosenActualReceived,psiReceived,chosenPhysicalGenerators,v,chosenMovingPhysical]
#print axioms chosenPhysicalGenerators_eq
end
end Q484.Signed.Direct
