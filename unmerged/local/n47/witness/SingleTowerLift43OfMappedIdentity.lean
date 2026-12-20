import Q484.SignedFull.SingleTowerLift43
import Q484.SignedFull.ActualRightLift

namespace Q484.CompareFull.Split
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

theorem singleTowerLift43OfMappedIdentity {J G V F K : Type} [Fintype J] [Fintype G]
    [DecidableEq (J × G)] [Field F] [Field K]
    {R : ℝ} (hr : 8 ≤ R) (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card G)
    (v : V) (σ : F →+* K)
    (A U T lift : Matrix (J × G) (J × G) F)
    (Dstar D : Matrix (J × G) (J × G) K)
    (good : ∀ i j, i.2 ∉ except v → A.map σ i j = Dstar i j)
    (identity : lift.map σ = (A * U).map σ - Dstar + D * (1 - T.map σ))
    (c s : ℕ)
    (hu : ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    (lift.rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)) := by
  refine singleTowerLift43 hr except count v σ A U T lift Dstar D good ?_ c s hu ht
  rw [← identity]
  exact Q484.General.rank_map_lower σ lift

#print axioms singleTowerLift43OfMappedIdentity
end Q484.CompareFull.Split


