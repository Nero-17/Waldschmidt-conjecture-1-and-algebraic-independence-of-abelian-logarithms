import U31_lower
import Q484.Perimeter.DetBits
namespace Q484.Unnumbered

theorem u31_rank {E : ℕ} (hE : 0 < E) (bound : ℝ)
    (Z A F C G L : Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (frame : Z = 1 + F) (eq : Z - A = C + G + L)
    (den : ∀ i j, ∃ k : ℕ, (k : ℝ) ≤ bound ∧ ∃ t : ℤ, (2:ℝ)^k * C i j = t)
    (hG : ∀ i j, ∃ t : ℤ, G i j = (2:ℝ)^(100*E) * t)
    (hL : ∀ i j, |L i j| ≤ 1/(2:ℝ)^(100*E))
    (sel : ∀ i j, ∃ t : ℤ, |F i j - A i j - (2:ℝ)^(20*E) * t| ≤ 1/(2:ℝ)^(19*E)) :
    0 < C.rank ∧
    2 * (E:ℝ) - (2 + 2 * (Real.log (1 + (⌊bound⌋₊ : ℝ) / E) / Real.log 2)) ≤
      2 * (Real.log (C.rank : ℝ) / Real.log 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, upper, _, _, lower⟩ :=
    u31_lower hE bound Z A F C G L frame eq den hG hL sel
  apply Q484.Perimeter.detRankBits (B := ⌊bound⌋₊) (d := 2^E) (r := C.rank) rfl hE
  exact (div_le_iff₀ (by positivity)).mp (lower.trans upper)
#print axioms u31_rank
end Q484.Unnumbered
