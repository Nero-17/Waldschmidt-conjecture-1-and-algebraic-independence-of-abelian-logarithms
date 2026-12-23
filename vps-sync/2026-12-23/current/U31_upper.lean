import U31_reduce
import Q484.Perimeter.DetUpper
namespace Q484.Unnumbered

theorem u31_upper {E : ℕ} (hE : 0 < E) (bound : ℝ)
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
      |(1 - L').det| < (2:ℝ)^(2^E : ℕ) := by
  obtain ⟨hc, G', L', he, hg, hl⟩ := u31_reduce hE bound Z A F C G L frame eq den hG hL sel
  obtain ⟨hn, hu⟩ := Q484.Perimeter.det_upper (E := E) rfl hE L' hl
  refine ⟨hc, G', L', he, hg, hl, Q484.Perimeter.det_upper_norm (E := E) rfl L' hl,
    hn, hu, hu.trans_lt ?_⟩
  have ht : 1 / (2:ℝ)^(3*E) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact one_lt_pow₀ (by norm_num) (by omega)
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (by positivity)
#print axioms u31_upper
end Q484.Unnumbered
