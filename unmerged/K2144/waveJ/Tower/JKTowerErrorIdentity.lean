import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

theorem towerApproximateLiftErrorIdentity {I F K : Type} [Fintype I] [DecidableEq I]
    [Field F] [Field K] (σ : F →+* K) (lift : Matrix I I F)
    (L D C Dstar E : Matrix I I K) (hE : E = L - Dstar + D * (1 - C)) :
    L - (D * C + lift.map σ) = (Dstar - D) + (E - lift.map σ) := by
  rw [hE, mul_sub, mul_one]
  abel

end Q484.CompareFull.Split
