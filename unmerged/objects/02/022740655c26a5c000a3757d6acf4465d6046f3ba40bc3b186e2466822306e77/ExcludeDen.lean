import Q484.Division.Receive

namespace Q484.HeightGrid
open NumberField IsDedekindDomain Q484.Division

theorem station_prime_denominator {Base F : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (e : Ideal (𝓞 F) → ℕ) (height : ℝ)
    (bound : ∀ v : ↥(primesOverFinset place (𝓞 F)), (p : ℝ) ^ e v.val ≤ (2 : ℝ) ^ height) :
    ∃ den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F,
      (∀ v, den v ∈ v.val ^ e v.val) ∧
      (∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
        (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ) ^ height) := by
  refine ⟨fun v => (p : 𝓞 F) ^ e v.val, ?_, ?_⟩
  · intro v
    have hm := placeAbove_mem (NeZero.ne place) v hw
    change (p : 𝓞 F) ^ e v.val ∈ v.val ^ e v.val
    generalize e v.val = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mem_mul ih hm
  · intro v
    simp only [map_pow, map_natCast, norm_pow, receive_norm_cast, inv_pow]
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    rw [le_inv_mul_iff₀ (pow_pos hpos (e v.val)), mul_one]
    exact bound v

end Q484.HeightGrid
