import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.Crystal.NeroFirstCopy

theorem fixedUniqueNonzero {F G H G' H' : Type} [Field F] [Algebra F ℂ]
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup G'] [AddCommGroup H']
    (j : Fin 4) (scale a : F) (Λ : ℤ × ℤ → ℂ)
    (proj : ℂ →+ G) (target : ℂ →+ H)
    (sourceIso : G ≃+ G') (targetIso : H ≃+ H')
    (vc : G' →+ H') (dualC : H' →+ G')
    (ker : ∀ z, proj z = 0 ↔ ∃ x, Λ x = z)
    (degree : ∀ z, dualC (vc z) = firstDenominator j ^ 2 • z)
    (uniform : ∀ z, vc (sourceIso (proj z)) =
      targetIso (target (algebraMap F ℂ (scale * a) * z))) : a ≠ 0 := by
  intro ha
  let n := firstDenominator j ^ 2
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (firstDenominator_ne j)
  have hz (z : ℂ) : proj z = 0 := by
    have h := (degree (sourceIso (proj (z / n)))).symm
    rw [uniform, ha, mul_zero, map_zero, zero_mul, map_zero, map_zero, map_zero] at h
    change n • sourceIso (proj (z / n)) = 0 at h
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn] at h
    exact sourceIso.injective (h.trans (map_zero sourceIso).symm)
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact (Set.not_countable_univ : ¬ (Set.univ : Set ℂ).Countable)
    ((Set.countable_range Λ).mono (fun z _ => (ker z).mp (hz z)))

end Q484.Crystal.NeroFirstCopy
