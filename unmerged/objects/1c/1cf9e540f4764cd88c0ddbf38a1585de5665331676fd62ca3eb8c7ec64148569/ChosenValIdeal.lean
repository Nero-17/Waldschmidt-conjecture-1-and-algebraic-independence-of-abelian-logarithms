import Q484.Tensor.EnvelopeCost
import Q484.Tensor.EnvelopeVal

namespace Q484.HeightGrid
open scoped Classical
open Q484.Local NumberField IsDedekindDomain Q484.Smooth Q484.Tensor

variable {K : Type*} [Field K] [NumberField K]


private theorem chosenPrimeMultiplicity (w : HeightOneSpectrum (𝓞 K))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    emultiplicity w.asIdeal (∏ q ∈ S, q.asIdeal ^ n q) = if w ∈ S then ↑(n w) else 0 := by
  let p := w.asIdeal
  have hp : Prime p := by
    have h := w.isPrime
    refine ⟨w.ne_bot, fun hu => h.ne_top (Ideal.isUnit_iff.mp hu), ?_⟩
    intro I K
    simp_rw [Ideal.dvd_iff_le, IsConcreteLE.le_iff]
    contrapose!
    rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
    exact ⟨x * y, Ideal.mul_mem_mul hx hy, fun he => (h.mem_or_mem he).elim hx' hy'⟩

  have hi (q : HeightOneSpectrum (𝓞 K)) :
      emultiplicity p q.asIdeal = if w = q then 1 else 0 := by
    split
    · subst q
      exact (FiniteMultiplicity.of_not_isUnit hp.not_unit hp.ne_zero).emultiplicity_self
    · rename_i h
      apply emultiplicity_eq_zero.mpr
      intro hd
      have he := q.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)
      exact h (by ext; rw [← he])
  have hpow (q : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
      emultiplicity p (q.asIdeal ^ k) = if w = q then ↑k else 0 := by
    induction k with
    | zero => simp [emultiplicity_eq_zero.mpr (show ¬ p ∣ 1 from mt isUnit_of_dvd_one hp.not_unit)]
    | succ k ih =>
      rw [pow_succ, emultiplicity_mul hp, ih, hi]
      split <;> simp
  induction S using Finset.induction_on with
  | empty => simp [show emultiplicity w.asIdeal 1 = 0 from
      emultiplicity_eq_zero.mpr (mt isUnit_of_dvd_one hp.not_unit)]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, emultiplicity_mul hp, hpow, ih]
    by_cases hw : w = q
    · subst q; simp [hq]
    · simp [hw]

private theorem chosenFiniteSupport (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ) {H : ℝ}
    (ha : ∀ w, 0 ≤ a w) (hc : ∀ s, coefficientCost s f a ≤ H)
    (hn : ∀ p, (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ f (FinitePlace.mk p)) :
    (Function.support n).Finite := by
  classical
  have hv : Function.Injective (FinitePlace.mk (K := K)) :=
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (H * (Module.finrank ℚ K : ℝ) / Real.log 2)
  by_contra hi
  have hinf : (Function.support n).Infinite := hi
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq m
  apply (not_le_of_gt ((div_lt_iff₀ hlog).mp hm))
  refine le_trans ?_ (envelope_sum_le s FinitePlace.mk hv f a ha hc)
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp0 : n p ≠ 0 := hs hp
  have hp1 : (1 : ℝ) ≤ n p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
  have hp2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal from HeightOneSpectrum.one_lt_absNorm p)
  exact (le_mul_of_one_le_left hlog.le hp1).trans
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2)
      (Nat.cast_nonneg _)).trans (hn p))

theorem chosenValIdeal (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ) {H : ℝ}
    (hf : ∀ v, 0 ≤ f v) (ha : ∀ v, 0 ≤ a v) (hc : ∀ s, coefficientCost s f a ≤ H) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧ normalizedLogNorm D ≤ H ∧
      (∀ p : HeightOneSpectrum (𝓞 K), emultiplicity p.asIdeal D =
       ↑⌊f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ)⌋₊) ∧
      ∀ x : K, (∀ v : FinitePlace K, v x ≤ Real.exp (f v)) → IdealClears D x := by
  classical
  let n := fun p : HeightOneSpectrum (𝓞 K) =>
    ⌊f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ)⌋₊
  have hn : ∀ p, (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ f (FinitePlace.mk p) :=
    fun p => envelopeVal_cost p f hf
  have hs := chosenFiniteSupport n f a ha hc hn
  let S := hs.toFinset
  refine ⟨∏ p ∈ S, p.asIdeal ^ n p, ?_, envelope_cost S n FinitePlace.mk
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective f a ha hc (fun p _ => hn p), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.ne_bot
  · intro p
    rw [chosenPrimeMultiplicity]
    split
    · rfl
    · rename_i h
      have hz : n p = 0 := by
        by_contra hne
        exact h (hs.mem_toFinset.mpr hne)
      change 0 = (n p : ℕ∞)
      rw [hz,Nat.cast_zero]
  intro x hfx r hr
  have hm (p : HeightOneSpectrum (𝓞 K)) : r ∈ p.asIdeal ^ n p := by
    by_cases hp : p ∈ S
    · have hle : (∏ q ∈ S, q.asIdeal ^ n q) ≤ p.asIdeal ^ n p := by
        rw [← Finset.mul_prod_erase S (fun q => q.asIdeal ^ n q) hp]
        exact Ideal.mul_le_left
      exact hle hr
    · have hz : n p = 0 := by
        by_contra hne
        exact hp (hs.mem_toFinset.mpr hne)
      simp [hz]
  have hint : algebraMap (𝓞 K) K r * x ∈ (algebraMap (𝓞 K) K).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro p
    rw [map_mul, p.valuation_of_algebraMap]
    refine (mul_le_mul' ((p.intValuation_le_pow_iff_mem r (n p)).mpr (hm p))
      (show p.valuation K x ≤ WithZero.exp (n p : ℤ) from
        envelopeVal_le p x f hfx)).trans ?_
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  obtain ⟨b, hb⟩ := hint
  exact ⟨b, hb.symm⟩

#print axioms chosenValIdeal
end Q484.HeightGrid
