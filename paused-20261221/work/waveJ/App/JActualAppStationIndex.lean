import Q484.Spectral.StationEmbedding

namespace Q484.Spectral

def stationIndex29 (s : ℕ) : ℕ → ChainSites s
  | 0 => .inl 0
  | i + 1 => if hi : i < s then .inr ⟨i, hi⟩ else .inl 1

theorem stationIndexSimple29 (s : ℕ) :
    ∀ i j, i < j → j ≤ s + 1 → stationIndex29 s i ≠ stationIndex29 s j := by
  intro i j hij hj
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      by_cases hj' : j < s
      · simp [stationIndex29, hj']
      · simp [stationIndex29, hj']
    | succ i =>
      have hi : i < s := by omega
      by_cases hj' : j < s
      · have hne : i ≠ j := by omega
        simp [stationIndex29, hi, hj', hne]
      · simp [stationIndex29, hi, hj']

theorem stationIndexCover29 (s : ℕ) :
    ∀ t, ∃ i ≤ s + 1, stationIndex29 s i = t := by
  intro t
  cases t with
  | inl b =>
    fin_cases b
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨s + 1, le_rfl, by simp [stationIndex29]⟩
  | inr j =>
    exact ⟨j.val + 1, Nat.succ_le_succ j.isLt.le, by simp [stationIndex29, j.isLt]⟩

#print axioms stationIndexSimple29
#print axioms stationIndexCover29
end Q484.Spectral
