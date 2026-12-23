import Q484.Division.Normalization
namespace Q484.OneEquation
open NumberField
open scoped Classical

theorem n12Layers {K I : Type} [Field K] [NumberField K] [Fintype I]
    (excluded : I → Finset ℕ) (threshold : I → ℕ)
    (available : I → ℕ → ℕ → Prop)
    (h : ∀ i p, p.Prime → p ∉ excluded i → ∀ m, threshold i ≤ m →
      Nat.Coprime p m → available i p m) :
    ∃ P M : ℕ, ∀ p : ℕ, p.Prime → P < p →
      (∀ m : ℕ, M ≤ m → Nat.Coprime p m →
        (∀ i, available i p m) ∧
        (∀ v : Ideal (𝓞 K), v.LiesOver (Ideal.span {(p : ℤ)}) → (m : 𝓞 K) ∉ v)) ∧
      ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ M ≤ m ∧ Nat.Coprime p m ∧ ∀ i, available i p m := by
  let bad := Finset.univ.biUnion excluded
  let M := Finset.univ.sup threshold + 1
  refine ⟨bad.sup id, M, ?_⟩
  intro p hp hpgt
  have avoid (i : I) : p ∉ excluded i := by
    intro hmem
    have hb : p ∈ bad := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hmem⟩
    exact (not_le_of_gt hpgt) (Finset.le_sup (f := id) hb)
  have all (m : ℕ) (hm : M ≤ m) (hc : Nat.Coprime p m) : ∀ i, available i p m := by
    intro i
    have ht : threshold i ≤ Finset.univ.sup threshold :=
      Finset.le_sup (f := threshold) (Finset.mem_univ i)
    exact h i p hp (avoid i) m (ht.trans ((Nat.le_succ _).trans hm)) hc
  constructor
  · intro m hm hc
    refine ⟨all m hm hc, ?_⟩
    have hm0 : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm
    have hn : p ∉ m.primeFactors := fun he =>
      (hp.coprime_iff_not_dvd.mp hc) (Nat.mem_primeFactors.mp he).2.1
    exact Q484.Division.prime_to_level hm0 hp hn
  · intro n
    let m := p * (n + M) + 1
    have hmul := Nat.mul_le_mul_right (n + M) hp.one_lt.le
    rw [one_mul] at hmul
    have hM : M ≤ m := by unfold m; omega
    have hc : Nat.Coprime p m := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have h1 : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p (n+M))).mpr hd
      exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    exact ⟨m,by unfold m; omega,hM,hc,all m hM hc⟩
#print axioms n12Layers
end Q484.OneEquation
