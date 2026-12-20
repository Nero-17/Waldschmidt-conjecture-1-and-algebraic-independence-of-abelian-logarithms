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


theorem rankArchTorusLog (j : J) :
    constantCoeff (chosenPhysicalCenterLog x σ n z row col e j) =
      σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j)) := by
  simp [chosenPhysicalCenterLog]

#print axioms rankArchTorusLog
end
end Q484.Signed.Direct
