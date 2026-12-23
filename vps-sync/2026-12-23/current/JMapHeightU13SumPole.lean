import Q484.Height.BernardiShrink
namespace Q484.Height

theorem u13_sum_pole {E G I : Type*} [AddCommGroup E] [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (loc : G →+ E) (U : AddSubgroup E)
    (P : I → G) (hP : ∀ i, loc (P i) ∈ U)
    (x : G → ℚ_[p]) (pole : ∀ Q : G, Q ≠ 0 → loc Q ∈ U → 1 < ‖x Q‖) :
    ∀ i j : I, P i + P j ≠ 0 →
      loc (P i + P j) ∈ U ∧ 1 < ‖x (P i + P j)‖ := by
  intro i j hne
  have hs : loc (P i + P j) ∈ U := by
    rw [map_add]
    exact U.add_mem (hP i) (hP j)
  exact ⟨hs,pole _ hne hs⟩

theorem u13_double_pole {E G I : Type*} [AddCommGroup E] [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] (loc : G →+ E) (U : AddSubgroup E)
    (P : I → G) (hP : ∀ i, loc (P i) ∈ U)
    (x : G → ℚ_[p]) (pole : ∀ Q : G, Q ≠ 0 → loc Q ∈ U → 1 < ‖x Q‖)
    (i : I) (hne : (2 : ℕ) • P i ≠ 0) :
    1 < ‖x ((2 : ℕ) • P i)‖ := by
  rw [two_nsmul] at hne ⊢
  exact (u13_sum_pole p loc U P hP x pole i i hne).2
end Q484.Height
