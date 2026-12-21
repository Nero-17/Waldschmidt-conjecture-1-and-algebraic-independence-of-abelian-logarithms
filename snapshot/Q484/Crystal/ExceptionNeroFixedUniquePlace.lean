import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open NumberField

theorem fixedUniquePlace (E : Type) [Field E] [NumberField E] :
    ∃ v₀ : Ideal (𝓞 E), v₀.IsMaximal ∧ v₀.LiesOver (Ideal.span {(3 : ℤ)}) := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr
    (by norm_num)
  have hm : P.IsMaximal := hp.isMaximal (by simp [P])
  obtain ⟨v₀, _, hv, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal (𝓞 E)) (by
      intro x hx
      change algebraMap ℤ (𝓞 E) x = 0 at hx
      have : x = 0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 E))
        (hx.trans (map_zero _).symm)
      simp [this])
  have hl : v₀.LiesOver P := ⟨he.symm⟩
  exact ⟨v₀, Ideal.IsMaximal.of_liesOver_isMaximal v₀ P, hl⟩

#print axioms fixedUniquePlace
end Q484.Crystal.NeroFirstCopy
