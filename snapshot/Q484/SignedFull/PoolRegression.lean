import Q484.Main.StageSequence

namespace Q484.Signed
open Q484.Main Filter

theorem pool_power_lower (s : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (prime : ∀ p ∈ s, Nat.Prime p) (dvd : ∀ p ∈ s, ∃ k : ℕ, p ∣ m^k) :
    2^s.card ≤ m := by
  have sub : s ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨k,hk⟩ := dvd p hp
    exact Nat.mem_primeFactors.mpr ⟨prime p hp,(prime p hp).dvd_of_dvd_pow hk,hm.ne'⟩
  have hprod : (∏ p ∈ s, p) ∣ m := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd m)
    rw [← Finset.prod_sdiff sub (f := fun q : ℕ => q)]
    exact dvd_mul_left _ _
  calc
    2^s.card = ∏ _p ∈ s, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' (fun p hp => (prime p hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm hprod

theorem pool_regression (d : ℕ) (j m : ℕ → ℕ) (pool : ℕ → Finset ℕ)
    (many : ∀ᶠ t in atTop, t ≤ (pool t).card)
    (primes : ∀ᶠ t in atTop, ∀ p ∈ pool t, Nat.Prime p)
    (divides : ∀ᶠ t in atTop, ∀ p ∈ pool t, ∃ k : ℕ, p ∣ (m t)^k)
    (size : ∀ᶠ t in atTop, 0 < m t ∧ m t ≤ 2 * stageSize d t (j t)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (many.and (primes.and (divides.and size)))
  let D := 100^d
  let n := N + 2*D + 2
  let t := 2^(n+n)
  have hnt : n+n < t := Nat.lt_two_pow_self
  have hn : 2*D ≤ n := by unfold n; omega
  have ht : N ≤ t := by
    have : N ≤ n := by unfold n; omega
    omega
  obtain ⟨hs,hp,hd,hm,hu⟩ := hN t ht
  have hlow := (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans
    (pool_power_lower _ _ hm hp hd)
  have hhigh : 2^t ≤ 2*t^D := hlow.trans (hu.trans
    (Nat.mul_le_mul_left 2 (stageSize_anti d t (by omega) (Nat.zero_le (j t)))))
  have hsmall : 1+(n+n)*D < t := by
    have h := Nat.mul_le_mul_left n hn
    have hn' : n+1 ≤ 2^n := Nat.lt_two_pow_self
    have h' := Nat.mul_le_mul hn' hn'
    unfold t
    rw [pow_add]
    apply lt_of_lt_of_le _ h'
    have hnpos : 0 < n := by unfold n; omega
    nlinarith only [h,hnpos]
  have hbad : 2*t^D < 2^t := by
    unfold t at *
    rw [← pow_mul, ← pow_succ']
    exact pow_lt_pow_right₀ (by decide) (by simpa [Nat.add_comm] using hsmall)
  exact (not_lt_of_ge hhigh) hbad

end Q484.Signed
