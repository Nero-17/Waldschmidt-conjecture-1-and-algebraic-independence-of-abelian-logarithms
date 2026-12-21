import JQNRankCorpet
import JQNRankNodes
namespace Q484.AddChange
theorem divided_node_precision {R L : Type} [CommRing R] [NormedField L]
    (f : R →+* L) (unitBound : ∀ x, ‖f x‖ ≤ 1)
    (ultra : ∀ x y : L, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (I : Ideal R) (r : ℝ)
    (hr : 0 ≤ r) (hi : ∀ x ∈ I, ‖f x‖ ≤ r) (q t : ℕ)
    (a : L) (ha : r * ‖a‖ ≤ 1) (D w x b y : R) (hD : f D ≠ 0)
    (u : L) (hu : u = f w / f D) (hb : ‖f b‖ = 1) (hy : y ∈ I ^ t)
    (he : b * (w - x) = D * (2 : R)^q * y) :
    ‖(u - f x / f D) * a ^ t‖ ≤ ‖(2 : L)‖ ^ q := by
  have eq : f b * (u - f x / f D) = (2 : L)^q * f y := by
    rw [hu, ← sub_div, ← map_sub, ← mul_div_assoc, ← map_mul, he, map_mul, map_mul, map_pow, map_ofNat]
    rw [mul_assoc, mul_div_cancel_left₀ _ hD]
  have h := Q484.Main.norm_node_precision f unitBound ultra I r hr hi q t y hy a ha
  rw [← eq, mul_assoc, norm_mul (f b), hb, one_mul] at h
  exact h
theorem finite_node_precision {R L α : Type} [CommRing R] [NormedField L]
    (f : R →+* L) (D : R) (hD : f D ≠ 0)
    (P : α → Ideal R) (cop : ∀ i j, i ≠ j → IsCoprime (P i) (P j))
    (m d : α → ℕ) (x : α → R) (s : Finset α)
    (factor : (∏ i ∈ s, P i ^ d i) = Ideal.span ({D} : Set R))
    (unitBound : ∀ x, ‖f x‖ ≤ 1)
    (ultra : ∀ x y : L, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (I : Ideal R) (r : ℝ)
    (hr : 0 ≤ r) (hi : ∀ x ∈ I, ‖f x‖ ≤ r) (q t : ℕ)
    (a : L) (ha : r * ‖a‖ ≤ 1) (i : α) (his : i ∈ s)
    (localDiv : ∀ e ∈ P i ^ (m i + d i), ∃ b y : R, ‖f b‖ = 1 ∧ y ∈ I ^ t ∧ b * e = D * (2 : R)^q * y) :
    ∃ z : R, ∀ u : L, (∃ l ∈ ∏ j ∈ s, P j ^ m j, u = f z / f D + f l) →
      ‖(u - f (x i) / f D) * a ^ t‖ ≤ ‖(2 : L)‖ ^ q := by
  obtain ⟨z, hz⟩ := finite_power_divided_nodes f D hD P cop m d x s factor
  refine ⟨z, ?_⟩
  intro u hu
  obtain ⟨w, hw, hn⟩ := hz u hu
  obtain ⟨b, y, hb, hy, he⟩ := localDiv _ (hn i his)
  exact divided_node_precision f unitBound ultra I r hr hi q t a ha D w (x i) b y hD u hw hb hy he
end Q484.AddChange
