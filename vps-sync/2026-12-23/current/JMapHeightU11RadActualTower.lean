import Q484.Division.Ramification
import Mathlib
namespace Q484.Mixed
open NumberField Module Q484.Division UniqueFactorizationMonoid
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

theorem u11RadActualTower (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
    (T : Finset ℕ) (hu : unramifiedOutside K L T)
    (W : ℕ → Finset ℕ) (P : ℕ → ℕ → Ideal (𝓞 L))
    (above : ∀ q ∈ T, ∀ w ∈ W q, (P q w).IsMaximal ∧
      (P q w).LiesOver (Ideal.span {(q : ℤ)}))
    (unique : ∀ q ∈ T, Set.InjOn (P q) (W q : Set ℕ))
    (cover : ∀ q ∈ T, ∀ p : Ideal (𝓞 L), p.IsMaximal →
      p.LiesOver (Ideal.span {(q : ℤ)}) → ∃ w ∈ W q, P q w = p) :
    let D := differentIdeal (𝓞 K) (𝓞 L)
    |(discr L : ℝ)| = |(discr K : ℝ)| ^ finrank K L *
      ↑(∏ q ∈ T, q ^ (∑ w ∈ W q, (normalizedFactors D).count (P q w) *
        (P q w).inertiaDeg ℤ) : ℕ) := by
  intro D
  let f : (Σ _ : ℕ, ℕ) → Ideal (𝓞 L) := fun x => P x.1 x.2
  let S := T.sigma (fun q => W q)
  have hd : D ≠ ⊥ := differentIdeal_ne_bot
  have support : (normalizedFactors D).toFinset ⊆ S.image f := by
    intro p hp
    have hp' := (Ideal.mem_normalizedFactors_iff hd).mp (Multiset.mem_toFinset.mp hp)
    haveI : p.IsPrime := hp'.1
    have hne : p ≠ ⊥ := fun h => hd (le_bot_iff.mp (h ▸ hp'.2))
    haveI : NeZero p := ⟨hne⟩
    haveI : p.IsMaximal := hp'.1.isMaximal hne
    let q := (p.under ℤ).absNorm
    have hq : q.Prime := Nat.absNorm_under_prime p
    have hlie : p.LiesOver (Ideal.span {(q : ℤ)}) := ⟨Int.ideal_span_absNorm_eq_self _⟩
    have hT : q ∈ T := by
      by_contra hn
      let v := p.under (𝓞 K)
      haveI : v.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal p
      have hv : v.LiesOver (Ideal.span {(q : ℤ)}) := by
        constructor
        rw [show v = p.under (𝓞 K) from rfl,Ideal.under_under]
        exact Int.ideal_span_absNorm_eq_self _
      have he := hu q hq hn v inferInstance hv p inferInstance inferInstance
      rw [Ideal.ramificationIdx'_eq_ramificationIdx v p (NeZero.ne v)] at he
      exact (not_dvd_differentIdeal_iff.mpr (Ideal.ramificationIdx_eq_one_iff.mp he))
        (Ideal.dvd_iff_le.mpr hp'.2)
    obtain ⟨w,hw,eq⟩ := cover q hT p inferInstance hlie
    exact Finset.mem_image.mpr ⟨⟨q,w⟩,Finset.mem_sigma.mpr ⟨hT,hw⟩,eq⟩
  have inj : Set.InjOn f (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨q,w⟩ hx ⟨r,z⟩ hy h
    obtain ⟨hq,hw⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hr,hz⟩ := Finset.mem_sigma.mp hy
    change P q w = P r z at h
    have hq' := (above q hq w hw).2
    have hr' := (above r hr z hz).2
    rw [Ideal.liesOver_iff,h] at hq'
    rw [Ideal.liesOver_iff] at hr'
    have eq := congrArg Ideal.absNorm (hq'.trans hr'.symm)
    have hqr : q = r := by simpa using eq
    subst r
    have hwz : w = z := unique q hq hw hz h
    subst z
    rfl
  have prod : D = ∏ x ∈ S, f x ^ (normalizedFactors D).count (f x) := by
    calc
      D = (normalizedFactors D).prod := (Ideal.prod_normalizedFactors_eq_self hd).symm
      _ = _ := by rw [Finset.prod_multiset_count_of_subset _ _ support,Finset.prod_image inj]
  have norm : Ideal.absNorm D = ∏ q ∈ T, q ^ (∑ w ∈ W q,
      (normalizedFactors D).count (P q w) * (P q w).inertiaDeg ℤ) := by
    conv_lhs => rw [prod,map_prod]
    unfold S
    rw [Finset.prod_sigma]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun w hw => ?_
    haveI : (P q w).IsMaximal := (above q hq w hw).1
    haveI : (P q w).LiesOver (Ideal.span {(q : ℤ)}) := (above q hq w hw).2
    unfold f
    simp only [map_pow, ← Ideal.natAbs_pow_inertiaDeg (q : ℤ) (P q w),
      Int.natAbs_natCast, ← pow_mul, Nat.mul_comm]
  rw [← norm, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
    Nat.cast_mul,Nat.cast_pow,mul_comm]
end Q484.Mixed
