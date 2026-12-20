import JKTowerErrorIdentity

namespace Q484.CompareFull.Split

theorem towerApproximateLiftTail {I F K : Type} [Fintype I] [DecidableEq I]
    [Field F] [NormedField K] [IsUltrametricDist K] (σ : F →+* K) (lift : Matrix I I F)
    (L D C Dstar E : Matrix I I K) (hE : E = L - Dstar + D * (1 - C))
    (P : ℝ) (tail : ∀ i j, ‖Dstar i j - D i j‖ ≤ (2 : ℝ)^(-40*P))
    (err : ∀ i j, ‖E i j - σ (lift i j)‖ ≤ (2 : ℝ)^(-40*P)) :
    ∀ i j, ‖(L - (D * C + lift.map σ)) i j‖ ≤ (2 : ℝ)^(-40*P) := by
  rw [towerApproximateLiftErrorIdentity σ lift L D C Dstar E hE]
  intro i j
  change ‖(Dstar i j - D i j) + (E i j - σ (lift i j))‖ ≤ _
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (tail i j) (err i j))

end Q484.CompareFull.Split
