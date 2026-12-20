import Q484.MixedSlots.ThreeGridZeroRawIntegralN7
namespace Q484.MixedSlots
open Q484.Smooth Q484.Arch Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 2600000
theorem threeGridPackIntegralN7 {V I L : Type} [Field L] [CharZero L]
    (p : MvPolynomial (V ⊕ I) L) (b : ℕ)
    (hp : ∀ d, IsIntegral ℤ ((b:L)*p.coeff d)) (m : V →₀ ℕ) (n : I →₀ ℕ) :
    IsIntegral ℤ ((b:L)*((threeGridPack p).coeff m).coeff n) := by
  have pack (d : (V ⊕ I) →₀ ℕ) (a : L) :
      ∃ u v, threeGridPack (monomial d a) = monomial u (monomial v a) := by
    induction d using Finsupp.induction with
    | zero => exact ⟨0,0,by change threeGridPack (C a) = C (C a); simp [threeGridPack]⟩
    | single_add j n d _ _ ih =>
      obtain ⟨u,v,h⟩ := ih
      rw [monomial_single_add,map_mul,map_pow,h]
      cases j with
      | inl j =>
        refine ⟨Finsupp.single j n + u,v,?_⟩
        rw [show threeGridPack (X (.inl j) : MvPolynomial (V ⊕ I) L) = X j by simp [threeGridPack],
          X_pow_eq_monomial,monomial_mul,one_mul]
      | inr j =>
        refine ⟨u,Finsupp.single j n + v,?_⟩
        rw [show threeGridPack (X (.inr j) : MvPolynomial (V ⊕ I) L) = C (X j) by simp [threeGridPack],
          ← map_pow, X_pow_eq_monomial, C_mul_monomial, monomial_mul, one_mul]
  rw [p.as_sum,map_sum,coeff_sum,coeff_sum,Finset.mul_sum]
  change (∑ d ∈ p.support, (b:L)*((threeGridPack (monomial d (p.coeff d))).coeff m).coeff n) ∈ (integralClosure ℤ L).toSubring
  apply (integralClosure ℤ L).toSubring.sum_mem
  intro d _
  obtain ⟨u,v,h⟩ := pack d (p.coeff d)
  rw [h,coeff_monomial]
  split
  · rw [coeff_monomial]
    split
    · exact hp d
    · rw [mul_zero]; exact (integralClosure ℤ L).toSubring.zero_mem
  · simp

theorem threeGridZeroTaylorIntegralN7 {K L Ω ι V : Type}
    [Field K] [NumberField K] [Field L] [CharZero L] [Algebra L K]
    [Fintype ι] [Fintype V] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) (b : ℕ)
    (integral : ∀ t (a : JetIndex d (J+1)) n, IsIntegral ℤ ((b:L) *
      (nodeDerivativePolynomial (zeroWordD (threeGridField (threeGridManyFieldN6 r₁ r₂ g₂)))
        (q t) a.val).coeff n)) :
    ∀ s, C (b:K) * threeGridZeroRawF J r₁ r₂ g₂ q s ∈
      jetIntegral _ (integralClosure ℤ K).toSubring := by
  apply threeGridZeroRawIntegralN7 J r₁ r₂ g₂ q b
  intro t a ha m n
  exact threeGridPackIntegralN7 _ b (integral t ⟨a,Nat.lt_succ_of_le ha⟩) m n

#print axioms threeGridZeroTaylorIntegralN7
end Q484.MixedSlots
