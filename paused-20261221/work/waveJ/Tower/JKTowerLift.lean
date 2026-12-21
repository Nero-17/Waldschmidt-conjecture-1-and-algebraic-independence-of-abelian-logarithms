import JTowerLift
import SingleTowerLift43OfMappedIdentity

namespace Q484.CompareFull.Split

theorem towerLiftSourceIdentity {I F K : Type} [Fintype I] [DecidableEq I]
    [Field F] [Field K] (σ : F →+* K) (A U B C T : Matrix I I F) :
    (A * U - B + C * (1 - T)).map σ =
      (A * U).map σ - B.map σ + C.map σ * (1 - T.map σ) := by
  change σ.mapMatrix (A * U - B + C * (1 - T)) =
    σ.mapMatrix (A * U) - σ.mapMatrix B + σ.mapMatrix C * (1 - σ.mapMatrix T)
  rw [map_add, map_sub, map_mul σ.mapMatrix C, map_sub, map_one]

theorem singleTowerLift43FromSource {J G V F K : Type} [Fintype J] [Fintype G]
    [DecidableEq (J × G)] [Field F] [Field K]
    {R : ℝ} (hr : 8 ≤ R) (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card G)
    (v : V) (σ : F →+* K)
    (A U B C T : Matrix (J × G) (J × G) F)
    (hs : ∀ i j, (A - B) i j ≠ 0 → i.2 ∈ except v)
    (c s : ℕ)
    (hu : ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    ((A * U - B + C * (1 - T)).rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)) :=
  singleTowerLift43OfMappedIdentity hr except count v σ A U T
    (A * U - B + C * (1 - T)) (B.map σ) (C.map σ)
    (towerLiftGoodRowsOfZeroDifference σ (except v) A B (B.map σ) rfl hs)
    (towerLiftSourceIdentity σ A U B C T) c s hu ht

end Q484.CompareFull.Split
