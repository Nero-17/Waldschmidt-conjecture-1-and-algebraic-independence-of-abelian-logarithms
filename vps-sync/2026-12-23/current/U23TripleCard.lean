import Mathlib
open NumberField Module Filter
open scoped NumberField Classical
namespace Q484.Unnumbered20

theorem u23_triple_card (F L : Type) [Field F] [NumberField F] [Fintype L]
    (places : Finset (Ideal (𝓞 F))) (stage A B : ℕ)
    (hp : places.card ≤ Module.finrank ℚ F)
    (hd : Module.finrank ℚ F ≤ 2 ^ (A * stage))
    (hl : Fintype.card L ≤ 2 ^ (B * stage))
    (hs : A + B + A ≤ stage) :
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) := by
  have he : Fintype.card (F →ₐ[ℚ] ℂ) ≤ Module.finrank ℚ F := by
    rw [Fintype.card_eq_nat_card]
    exact card_algHom_le_finrank ℚ F ℂ
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe]
  refine (Nat.mul_le_mul (hp.trans hd) (Nat.mul_le_mul hl (he.trans hd))).trans ?_
  rw [← pow_add, ← pow_add, ← add_assoc, ← add_mul, ← add_mul, sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right stage hs)

theorem u23_triple_card_eventually {ι : Type*} {l : Filter ι}
    (stage : ι → ℕ) (growth : Tendsto stage l atTop) (A B : ℕ) :
    ∀ᶠ i in l, ∀ (F L : Type) [Field F] [NumberField F] [Fintype L]
      (places : Finset (Ideal (𝓞 F))), places.card ≤ Module.finrank ℚ F →
      Module.finrank ℚ F ≤ 2 ^ (A * stage i) → Fintype.card L ≤ 2 ^ (B * stage i) →
      Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^((stage i)^2) := by
  filter_upwards [growth.eventually (eventually_ge_atTop (A+B+A))] with i hi
  intro F L _ _ _ places hp hd hl
  exact u23_triple_card F L places (stage i) A B hp hd hl hi
end Q484.Unnumbered20
