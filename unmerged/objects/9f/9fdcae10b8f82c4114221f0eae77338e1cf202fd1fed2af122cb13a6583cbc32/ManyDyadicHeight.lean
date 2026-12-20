import Q484.SingleCrystal.StreamPrincipalChoice
import Q484.SingleCrystal.StreamPrincipalHeight
import Q484.CompareFull.PrincipalScale
import Q484.Scales.CoordinateWave
namespace Q484.JointCrystal
open Q484.SingleCrystal Q484.Scales Q484.Smooth Q484.CompareFull Q484.MovingCompare Filter
set_option maxHeartbeats 1400000

theorem manyDyadicHeight {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {k : ℕ} (hk : 2 ≤ k) {r c : ℝ} (hc : r < c) :
    ∀ᶠ i in atTop,
    let U := auxU k (seq i)
    let N := (seq i)^k
    let s := gridS k (seq i)
    let x := gridY (seq i)
    ∀ {H m : ℕ} {X Rows Cols : Type} [Fintype X] [Fintype Cols] [DecidableEq Cols]
      [Fintype Rows] [DecidableEq Rows],
    (X ≃ Fin H × Rows) → ((Fin m → Fin N) ↪ Cols) →
    ∀ {A : Matrix Rows Cols ℂ} {D : Matrix Cols Rows ℂ}, D*A = 1 →
    0 < H → 0 < m → Fintype.card X ≤ 2^(U/2) →
    ∀ (bits width : ℕ) (W logCost : ℝ),
    let M := gridM U ⌊W⌋₊
    let T := gridT U ⌈logCost⌉₊
    let bits₀ := gridBits U ⌊W⌋₊ ⌈logCost⌉₊
    let rank := coordinateRank H m N s x ((Fintype.card X:ℝ) / smoothR (seq i)^10)
    0 < width → bits+1 ≤ U →
    (bits₀:ℝ) ≤ (seq i:ℝ)*smoothR (seq i)^r → logCost ≤ (seq i:ℝ)*smoothR (seq i)^r →
    (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
      (((waveIndices x).card:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
        (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^bits ≤
      1 + Real.sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
        (2:ℝ)^((seq i:ℝ)*smoothR (seq i)^c) := by
  filter_upwards [streamPrincipalChoice paper hk,streamPrincipalHeight paper k hc] with i choice height
  intro U N s x H m X Rows Cols _ _ _ _ _ e f A D hda hH hm hd bits width W logCost
    M T bits₀ rank hwidth hn hbit hlog
  obtain ⟨ht,he,hw,hr,hx,_⟩ := choice e f hda hH hm hd ⌊W⌋₊ ⌈logCost⌉₊ 0 bits₀
    (Nat.zero_le _) le_rfl
  exact height bits width (Fintype.card X) (waveIndices x).card rank M T bits₀ bits₀ logCost
    hwidth hn ht hbit he hw hr hx hlog

#print axioms manyDyadicHeight
end Q484.JointCrystal
