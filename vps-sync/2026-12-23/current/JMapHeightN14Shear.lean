import Q484.Mixed.Kummer
namespace Q484.Mixed

theorem n14Shear {A G : Type*} [AddCommGroup A] [Group G] [DistribMulAction G A]
    (c : ℕ) (divisible : ∀ n : ℕ, 0 < n → ∀ v : A, ∃ t : A, n • t = v)
    (N : ℕ) (hN : 0 < N) (q : A)
    (orbit : ∀ t : A, N • t = 0 → ∃ g : G, g • q = q + c • t)
    (ℓ : ℕ) (prime : ℓ.Prime) (hd : ℓ ∣ N) (good : ¬ ℓ ∣ c)
    {I : Type*} (label : I → A) (torsion : ∀ i, ℓ • label i = 0) :
    ∃ lift : I → G, ∀ i,
      (N / ℓ) • (lift i • q - q) = label i ∧
      lift i • ((N / ℓ) • q) = (N / ℓ) • q + label i ∧
      ℓ • ((N / ℓ) • q) = N • q := by
  have hc : c.Coprime ℓ := (prime.coprime_iff_not_dvd.mpr good).symm
  choose lift h using fun i => remond_shear (G := G) hN hd hc q divisible orbit (label i) (torsion i)
  refine ⟨lift,fun i => ⟨h i,?_,Q484.Criterion.kummer_division hd q⟩⟩
  have he := h i
  rw [smul_sub] at he
  have comm (n : ℕ) : lift i • (n • q) = n • (lift i • q) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]
  rw [comm]
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
end Q484.Mixed
