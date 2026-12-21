import JMTowerC

namespace Q484.HeightGrid
open Q484.Local
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem towerMergedBlockBudget {I D F W : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {s : ℕ}
    (r : ℝ) (hr : 8 ≤ r) (N : ℕ) (enough : ⌈r^60⌉₊ ≤ N) :
    let size := ⌈r^60⌉₊
    let t := fun j : Fin (N / size) =>
      size + if j.val + 1 = N / size then N % size else 0
    0 < N / size ∧ ∀ j, r^31 ≤ 2 * (t j : ℝ) ∧ t j ≤ 2 * size ∧
      ∀ (order : W → I ≃ Fin (t j) × D) (V : Matrix (Fin s) (Fin (t j)) F) (v : W),
        ((1 - reindexedCorrection (order v) V).rank : ℝ) * r^31 ≤
          (Fintype.card I : ℝ) * (2*(s:ℝ)) := by
  intro size t
  have hp : 0 < r := by linarith
  have hsize : 0 < size := Nat.ceil_pos.mpr (show 0 < r^60 from pow_pos hp _)
  refine ⟨Nat.div_pos enough hsize, ?_⟩
  intro j
  have hmod := Nat.mod_lt N hsize
  have bounds : size ≤ t j ∧ t j ≤ 2 * size := by
    unfold t
    split <;> omega
  have length : r^31 ≤ 2 * (t j : ℝ) := by
    calc
      r^31 ≤ r^60 := pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide)
      _ ≤ (size : ℝ) := Nat.le_ceil _
      _ ≤ (t j : ℝ) := Nat.cast_le.mpr bounds.1
      _ ≤ 2 * (t j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (t j)]
  exact ⟨length, bounds.2, fun order V => towerInterpolationRankBudget order V r hr length⟩

end Q484.HeightGrid
