import Mathlib
namespace Q484.JTNRank
theorem boundary_dyadic {Y V B E : ℂ} {h q : ℕ}
    (eq : Y = V + B + E) (sign : Y = 0 ∨ Y = 1 ∨ Y = -1)
    (hb : ∃ p : ℤ, B = (2 : ℂ)^q * p)
    (he : ∃ a : ℤ, (2 : ℂ)^h * E = a) :
    ∃ z : ℤ, (2 : ℂ)^h * V = z := by
  obtain ⟨p, hp⟩ := hb
  obtain ⟨a, ha⟩ := he
  have hy : ∃ y : ℤ, Y = y := by
    rcases sign with h0 | h1 | hn
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by simpa using h1⟩
    · exact ⟨-1, by simpa using hn⟩
  obtain ⟨y, hy⟩ := hy
  refine ⟨(2 : ℤ)^h * (y - 2^q * p) - a, ?_⟩
  push_cast
  rw [← hy, eq, hp, ← ha]
  ring

theorem chamber_weight_sum_eq {ι κ L : Type*}
    [Fintype ι] [Fintype κ] (a : ι → L) (b : κ → L)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (heq : Set.range a = Set.range b) (w : L → ℝ) :
    ∑ i, w (a i) = ∑ j, w (b j) := by
  classical
  have hi : Finset.univ.image a = Finset.univ.image b := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using
      (show x ∈ Set.range a ↔ x ∈ Set.range b by rw [heq])
  calc
    _ = ∑ l ∈ Finset.univ.image a, w l := (Finset.sum_image ha.injOn).symm
    _ = ∑ l ∈ Finset.univ.image b, w l := by rw [hi]
    _ = _ := Finset.sum_image hb.injOn
end Q484.JTNRank
