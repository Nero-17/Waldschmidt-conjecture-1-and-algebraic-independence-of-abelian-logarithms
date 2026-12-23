import Mathlib
open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace Q484.Mixed
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable (v : Ideal (𝓞 K)) [hvmax : v.IsMaximal] [hl : v.LiesOver (Ideal.span {(q : ℤ)})]

def u11IntegerOrder (n : ℕ) : ℕ :=
  (normalizedFactors (Ideal.span {(n : 𝓞 K)})).count v

include hl hvmax

theorem u11IntegerOrder_zero {n : ℕ} (h : ¬ q ∣ n) :
    u11IntegerOrder v n = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hm
  have hv : (n : 𝓞 K) ∈ v :=
    (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hm)) (Ideal.subset_span (Set.mem_singleton _))
  have hi : (n : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [v.over_def (Ideal.span {(q : ℤ)}), Ideal.under_def, Ideal.mem_comap]
    simpa using hv
  exact h (by exact_mod_cast (Ideal.mem_span_singleton.mp hi))

theorem u11RadOrdInteger (hq : q.Prime) {n : ℕ} (hn : 0 < n) :
    u11IntegerOrder v n =
      (Ideal.span {(q : ℤ)}).ramificationIdx' v * n.factorization q := by
  have hp : (Ideal.span {(q : ℤ)}) ≠ ⊥ := by simp [hq.ne_zero]
  have hv : v ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp _
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(q : ℤ)}) =
      Ideal.span {(q : 𝓞 K)} := by rw [Ideal.map_span, Set.image_singleton]; simp
  have hq0 : Ideal.span {(q : 𝓞 K)} ≠ (0 : Ideal (𝓞 K)) := by
    simp [Ideal.zero_eq_bot, hq.ne_zero]
  have hc0 : Ideal.span {((ordCompl[q] n) : 𝓞 K)} ≠ (0 : Ideal (𝓞 K)) := by
    simp [Ideal.zero_eq_bot, (Nat.ordCompl_pos q hn.ne').ne']
  have he : (Ideal.span {(q : ℤ)}).ramificationIdx' v = u11IntegerOrder v q := by
    have hm : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(q : ℤ)}) ≠ ⊥ := by
      rw [hmap]
      exact hq0
    rw [Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hm
      (inferInstance : v.IsPrime) hv, hmap]
    rfl
  have hsplit : Ideal.span {(n : 𝓞 K)} =
      Ideal.span {(q : 𝓞 K)} ^ n.factorization q *
      Ideal.span {((ordCompl[q] n) : 𝓞 K)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hc := u11IntegerOrder_zero v (Nat.not_dvd_ordCompl hq hn.ne')
  rw [he]
  unfold u11IntegerOrder at hc ⊢
  rw [hsplit, normalizedFactors_mul (pow_ne_zero _ hq0) hc0,
    normalizedFactors_pow, Multiset.count_add, Multiset.count_nsmul, hc, add_zero, Nat.mul_comm]

theorem u11IntegerOrder_mono (hq : q.Prime) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    u11IntegerOrder v m ≤ u11IntegerOrder v n := by
  rw [u11RadOrdInteger v hq hm, u11RadOrdInteger v hq hn]
  exact Nat.mul_le_mul_left _ ((Nat.factorization_le_iff_dvd hm.ne' hn.ne').mpr h q)

#print axioms u11RadOrdInteger
#print axioms u11IntegerOrder_mono
end
end Q484.Mixed
