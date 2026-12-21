import JPGeoClear
namespace Q484.Main
variable {I : Type*} [Fintype I] (R : I → Type*) [∀ i, CommRing (R i)]
    (π f : ∀ i, R i) (s : ∀ i, Finset (R i))
theorem JQGeoClear_family
    (h : ∀ i, ∀ g ∈ s i, ∃ n : ℕ,
      π i ^ n * g ∈ Ideal.span ({f i} : Set (R i))) :
    ∃ n : ℕ, ∀ i, ∀ g ∈ Ideal.span (↑(s i) : Set (R i)),
      π i ^ n * g ∈ Ideal.span ({f i} : Set (R i)) := by
  classical
  choose m hm using fun i => JPGeoClear_span (π i) (f i) (s i) (h i)
  refine ⟨Finset.univ.sup m, ?_⟩
  intro i g hg
  have hi : m i ≤ Finset.univ.sup m :=
    Finset.le_sup (f := m) (Finset.mem_univ i)
  have heq : π i ^ Finset.univ.sup m * g =
      π i ^ (Finset.univ.sup m - m i) * (π i ^ m i * g) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  rw [heq]
  exact Ideal.mul_mem_left _ _ (hm i g hg)

theorem JQGeoClear_integral_evaluation
    (h : ∀ i, ∀ g ∈ s i, ∃ n : ℕ,
      π i ^ n * g ∈ Ideal.span ({f i} : Set (R i))) :
    ∃ n : ℕ, ∀ i, ∀ (L : Type) [NormedField L]
      (ev : R i →+* L), (∀ x, ‖ev x‖ ≤ 1) →
      ∀ g ∈ Ideal.span (↑(s i) : Set (R i)),
        ‖ev (π i)‖ ^ n * ‖ev g‖ ≤ ‖ev (f i)‖ := by
  obtain ⟨n, hn⟩ := JQGeoClear_family R π f s h
  refine ⟨n, ?_⟩
  intro i L _ ev hint g hg
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hn i g hg)
  calc
    ‖ev (π i)‖ ^ n * ‖ev g‖ = ‖ev (π i ^ n * g)‖ := by
      rw [map_mul, map_pow, norm_mul, norm_pow]
    _ = ‖ev (f i)‖ * ‖ev a‖ := by rw [ha, map_mul, norm_mul]
    _ ≤ ‖ev (f i)‖ := mul_le_of_le_one_right (norm_nonneg _) (hint a)
end Q484.Main
