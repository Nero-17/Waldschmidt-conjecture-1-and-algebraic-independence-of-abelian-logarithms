import JPackSevenChartUniform
namespace Q484.PackSeven

theorem n7_common_saturation_exponent {I : Type*} [Fintype I]
    (X : I → Type*) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < 1)
    (d a : ∀ j, X j → ℝ)
    (h : ∀ j, ∃ N : ℕ, ∀ x : X j, 0 ≤ a j x ∧ a j x ≤ d j x ∧
      ρ ^ N * d j x ≤ a j x) :
    ∃ N : ℕ, ∀ j, ∀ x : X j, a j x ≤ d j x ∧ ρ ^ N * d j x ≤ a j x := by
  classical
  choose N hN using h
  refine ⟨Finset.univ.sup N,?_⟩
  intro j x
  obtain ⟨ha,had,hd⟩ := hN j x
  have hle : N j ≤ Finset.univ.sup N := Finset.le_sup (f := N) (Finset.mem_univ j)
  have hp : ρ ^ Finset.univ.sup N ≤ ρ ^ N j :=
    pow_le_pow_of_le_one hρ.le hsmall.le hle
  exact ⟨had,(mul_le_mul_of_nonneg_right hp (ha.trans had)).trans hd⟩

end Q484.PackSeven
