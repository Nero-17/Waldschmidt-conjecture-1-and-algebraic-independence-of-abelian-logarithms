import Q484.MovingCompare.EncodedDigits
import Q484.Scales.CoordinateActualRank
import Q484.Upper.ChartLetters

namespace Q484.JointCrystal
open Q484.Smooth Q484.Scales Q484.MovingCompare Q484.Upper Filter
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

theorem entry75JinDigits {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ n : ℕ,
    let s := gridS k (m i)
    let x := gridY (m i)
    let encode := @encodeLetter (Fin (n*s) × Bool) k
    ∃ digitsOf : Fin (n*s) × Bool → ℤ → List (LetterSpace (Fin (n*s) × Bool) k),
      (∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter (m i) l ∧ encode t l = q) ∧
      (∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters (m i) d).map (encode t)) ∧
      ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
        ∃ d : Fin k → ℤ, (∀ j r, (digitFactor (m i) (d j) j r).natAbs ≤ m i) ∧
          z = ∑ j, ∏ r, digitFactor (m i) (d j) j r ∧
          digitsOf t z = (digitLetters (m i) d).map (encode t) := by
  classical
  filter_upwards [eventual_encoded_digits h hk] with i hd
  intro n s x encode
  obtain ⟨d,hw⟩ := hd n
  refine ⟨fun t z => if |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ then
    (digitLetters (m i) (d t z)).map (encode t) else [], ?_, ?_, ?_⟩
  · intro t z q hq
    dsimp only at hq
    split_ifs at hq with hz
    · exact ((hw t z hz).2.2 encode).2 q hq
    · simp at hq
  · intro t z hz
    exact ⟨d t z,if_pos hz⟩
  · intro t z hz
    exact ⟨d t z,(hw t z hz).1,(hw t z hz).2.1,if_pos hz⟩

theorem entry75JinCost {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let N := (m i)^k
      ∀ {H n : ℕ} {X F Y : Type} [Fintype X] [Fintype F] [DecidableEq F]
        [Fintype Y] [DecidableEq Y],
        (X ≃ Fin H × Y) → ((Fin n → Fin N) ↪ F) →
        ∀ {A : Matrix Y F ℂ} {B : Matrix F Y ℂ}, B*A = 1 →
        0 < H → 0 < n → Fintype.card X ≤ 2^(U/2) →
        let rank := coordinateRank H n N (gridS k (m i)) (gridY (m i))
          ((Fintype.card X:ℝ) / smoothR (m i)^10)
        rank ≤ ⌊(Fintype.card X:ℝ)/(2*(U:ℝ)^500)⌋₊ ∧ rank ≤ 2^U := by
  filter_upwards [h.coordinate_actual_rank hk] with i hi
  intro U N H n X F Y _ _ _ _ _ e f A B hba hH hn hd
  obtain ⟨_,hr,_,hc⟩ := hi e f hba hH hn hd
  exact ⟨Nat.le_floor hc,hr⟩
#print axioms entry75JinDigits
#print axioms entry75JinCost
end Q484.JointCrystal
