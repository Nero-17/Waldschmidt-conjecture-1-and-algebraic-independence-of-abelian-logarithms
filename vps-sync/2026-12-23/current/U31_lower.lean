import U31_upper
import Q484.Perimeter.DetLower
namespace Q484.Unnumbered

theorem u31_lower {E : ℕ} (hE : 0 < E) (bound : ℝ)
    (Z A F C G L : Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (frame : Z = 1 + F) (eq : Z - A = C + G + L)
    (den : ∀ i j, ∃ k : ℕ, (k : ℝ) ≤ bound ∧ ∃ t : ℤ, (2:ℝ)^k * C i j = t)
    (hG : ∀ i j, ∃ t : ℤ, G i j = (2:ℝ)^(100*E) * t)
    (hL : ∀ i j, |L i j| ≤ 1/(2:ℝ)^(100*E))
    (sel : ∀ i j, ∃ t : ℤ, |F i j - A i j - (2:ℝ)^(20*E) * t| ≤ 1/(2:ℝ)^(19*E)) :
    (∀ i j, ∃ t : ℤ, (2:ℝ)^⌊bound⌋₊ * C i j = t) ∧
    ∃ G' L' : Matrix (Fin (2^E)) (Fin (2^E)) ℝ, 1 = C + G' + L' ∧
      (∀ i j, ∃ t : ℤ, G' i j = (2:ℝ)^(4*E) * t) ∧
      (∀ i j, |L' i j| ≤ 1/(2:ℝ)^(4*E)) ∧
      (∀ v : Fin (2^E) → ℝ, ∑ i, (L'.mulVec v i)^2 ≤
        (1 / (2:ℝ)^(3*E))^2 * ∑ i, (v i)^2) ∧
      (1 - L').det ≠ 0 ∧
      |(1 - L').det| ≤ (1 + 1 / (2:ℝ)^(3*E))^(2^E : ℕ) ∧
      |(1 - L').det| < (2:ℝ)^(2^E : ℕ)
      ∧ (∃ z : ℤ, (2:ℝ)^(⌊bound⌋₊*C.rank) * (1 - L').det =
          (2:ℝ)^(4*E*((2^E : ℕ)-C.rank)) * z) ∧
      (2:ℝ)^(4*E*((2^E : ℕ)-C.rank)) / 2^(⌊bound⌋₊*C.rank) ≤ |(1 - L').det| := by
  obtain ⟨hc, G', L', he, hg, hl, hv, hn, hu, ht⟩ :=
    u31_upper hE bound Z A F C G L frame eq den hG hL sel
  have h : 1 - L' = C + G' := sub_eq_iff_eq_add.mpr he
  refine ⟨hc, G', L', he, hg, hl, hv, hn, hu, ht, ?_, ?_⟩
  · rw [h]
    exact Q484.Perimeter.det_lower_integral (B := ⌊bound⌋₊) (E := E) C G' hc hg
  · rw [h]
    apply (div_le_iff₀ (by positivity)).mpr
    exact Q484.Perimeter.det_lower (B := ⌊bound⌋₊) (E := E) C G' hc hg (by rw [← h]; exact hn)
#print axioms u31_lower
end Q484.Unnumbered
