import JActualAppNextFrame
namespace Q484.Unnumbered

theorem frame_rows1431 {E : ℕ} (hE : 0 < E)
    (C Z accelerated F : Matrix (Fin (2^E)) (Fin (2^E)) ℝ) (frame : Z = 1 + F)
    (first : ∀ u v, ∃ a : ℤ, |Z u v - accelerated u v - C u v -
      (2:ℝ)^(100*E) * a| ≤ 1/(2:ℝ)^(100*E))
    (second : ∀ u v, ∃ b : ℤ, |F u v - accelerated u v -
      (2:ℝ)^(20*E) * b| ≤ 1/(2:ℝ)^(19*E)) :
    ∃ G L : Matrix (Fin (2^E)) (Fin (2^E)) ℝ, 1 = C + G + L ∧
      (∀ i j, ∃ a : ℤ, G i j = (2 : ℝ) ^ (4 * E) * a) ∧
      (∀ i j, |L i j| ≤ 1 / (2 : ℝ) ^ (4 * E)) ∧
      (∀ i, (∑ j, |L i j|) ≤ 1 / (2 : ℝ) ^ (3 * E)) := by
  obtain ⟨G,L,hI,hG,hL⟩ :=
    frame_same_matrix_decomposition hE C Z accelerated F frame first second
  refine ⟨G,L,hI,hG,hL,?_⟩
  intro i
  calc
    _ ≤ ∑ _j : Fin (2 ^ E), 1 / (2 : ℝ) ^ (4 * E) :=
      Finset.sum_le_sum fun j _ => hL i j
    _ = (2 : ℝ) ^ E * (1 / (2 : ℝ) ^ (4 * E)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = 1 / (2 : ℝ) ^ (3 * E) := by
      rw [show 4 * E = E + 3 * E by omega, pow_add]
      field_simp

theorem commonDenominator1431 {I : Type*} (B : ℕ) (C : Matrix I I ℝ) :
    (∀ u v, ∃ b ≤ B, ∃ a : ℤ, (2 : ℝ)^b * C u v = a) ↔
    ∃ Z : Matrix I I ℤ, ∀ u v, (2 : ℝ)^B * C u v = Z u v := by
  classical
  constructor
  · intro den
    have hex : ∀ u v, ∃ z : ℤ, (2 : ℝ)^B * C u v = z := by
      intro u v
      obtain ⟨b, hb, a, ha⟩ := den u v
      refine ⟨(2 : ℤ)^(B - b) * a, ?_⟩
      calc
        _ = (2 : ℝ)^(B - b + b) * C u v := by rw [Nat.sub_add_cancel hb]
        _ = (2 : ℝ)^(B - b) * (a : ℝ) := by rw [pow_add, mul_assoc, ha]
        _ = _ := by simp
    choose z hz using hex
    exact ⟨Matrix.of z, fun u v => hz u v⟩
  · rintro ⟨Z, hZ⟩ u v
    exact ⟨B, le_rfl, Z u v, hZ u v⟩

end Q484.Unnumbered
