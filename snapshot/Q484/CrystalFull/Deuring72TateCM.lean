import Q484.CrystalFull.Deuring72Pole
import Q484.Crystal.TatePower

namespace Q484.Crystal

/-- Either a large element or its difference with the given transcendental
element is a transcendental pole. The norm need not be trivial on ℚ. -/
theorem deuring72_transcendental_pole {L : Type*}
    [NontriviallyNormedField L] [CharZero L] (x : L) (hx : Transcendental ℚ x) :
    ∃ t : L, Transcendental ℚ t ∧ 1 < ‖t‖ := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm L
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + ‖x‖) ha
  rw [← norm_pow] at hn
  by_cases h : IsAlgebraic ℚ (a ^ n)
  · refine ⟨a ^ n - x, ?_, ?_⟩
    · intro he
      apply hx
      simpa only [sub_sub_cancel] using IsAlgebraic.sub h he
    · have hb := norm_add_le (a ^ n - x) x
      rw [sub_add_cancel] at hb
      linarith
  · exact ⟨a ^ n, h, by linarith [norm_nonneg x]⟩

/-- The field of definition is algebraic over ℚ(j). Its original embedding
provides the transcendental element used to build another embedding at a pole.
The power lifts are needed only for the given ring of endomorphisms. -/
theorem deuring72_cm_algebraic {K L S : Type*} [Field K] [CharZero K]
    [NontriviallyNormedField L] [CharZero L] [IsAlgClosed L] [CompleteSpace L]
    [IsUltrametricDist L] [Ring S]
    (j : K) (ι : K →ₐ[ℚ] L)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ ({j} : Set K)) K)
    (E : (K →ₐ[ℚ] L) → Type*) [∀ f, AddCommGroup (E f)]
    [∀ f, Module S (E f)] [∀ f, FaithfulSMul S (E f)]
    (uniformize : ∀ f : K →ₐ[ℚ] L, 1 < ‖f j‖ →
      ∃ π : Lˣ → E f, Function.Surjective π ∧
        (∀ a (n : ℤ), π (a ^ n) = n • π a) ∧
        (∀ r : S, ∃ n : ℤ, ∀ a, r • π a = π (a ^ n)))
    (r : S) (nonScalar : ∀ n : ℤ, r ≠ (n : S)) : IsAlgebraic ℚ j := by
  by_contra hj
  have hx : Transcendental ℚ (ι j) := by
    intro h
    obtain ⟨p, hp, hzero⟩ := h
    apply hj
    refine ⟨p, hp, ι.injective ?_⟩
    change ι (Polynomial.aeval j p) = ι 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply ι j p]
    exact hzero
  obtain ⟨t, ht, hpole⟩ := deuring72_transcendental_pole (ι j) hx
  obtain ⟨f, hf⟩ := deuring72_pole_embedding (k := ℚ) j t hj ht ha
  obtain ⟨π, surj, power, lifts⟩ := uniformize f (by rw [hf]; exact hpole)
  obtain ⟨n, hn⟩ := scalar_from_power_lifts π surj power lifts r
  exact nonScalar n hn

#print axioms deuring72_transcendental_pole
#print axioms deuring72_cm_algebraic

end Q484.Crystal
