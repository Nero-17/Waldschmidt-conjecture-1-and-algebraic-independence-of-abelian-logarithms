import Q484.SignedFull.DirectFinalJetTorusBound

namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal MvPolynomial
variable {I J S F K : Type} [Field F] [NormedField K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)

variable [IsUltrametricDist K]

theorem finalJetTorusWeight_eval_bound (σ : F →+* K) (m : MarkIndex I J → K)
    (B : S → Matrix (Fin 2) (Fin 2) K) {H Q G : ℝ}
    (hχ : ∀ i, ‖eval₂Hom σ (manyEntries m B) (χ i)‖ ≤ H)
    (hq : ∀ i, ‖eval₂Hom σ (manyEntries m B) (q₀ i)‖ ≤ Q)
    (hg : ∀ t, ‖m (.inr t)‖ ≤ G) (i : Fin n) :
    ‖eval₂Hom σ (manyEntries m B) (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i)‖ ≤
      max 1 (max H (max Q G)) := by
  let W := max 1 (max H (max Q G))
  have h1 : 1 ≤ W := le_max_left _ _
  have h2 : max H (max Q G) ≤ W := le_max_right _ _
  have h3 := (le_max_right H (max Q G)).trans h2
  have hs (j : Col I J) : ‖(Pi.single (e i) 1 : Col I J → K) j‖ ≤ 1 := by
    by_cases h : j = e i <;> simp [Pi.single_apply,h]
  have sub (x y : K) (hx : ‖x‖ ≤ W) (hy : ‖y‖ ≤ W) : ‖x-y‖ ≤ W := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by simpa using hy))
  rw [finalJetTorusWeight_eval]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_le_one.trans h1)
  intro t _
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)).trans ?_
  refine sub _ _ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (sub _ _ ((hs _).trans h1) ?_) ?_)) ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs _)).trans ((hχ _).trans ((le_max_left _ _).trans h2))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs _)).trans ((hq _).trans ((le_max_left _ _).trans h3))
  · rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀
      (IsUltrametricDist.norm_natCast_le_one K _) (norm_nonneg _) (hs _))).trans
      ((hg _).trans ((le_max_right _ _).trans h3))

theorem finalJetTorusPolynomial_actual_bound (ρ : J → Fˣ) (k : Fin n → ℕ)
    (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    {H Q G D : ℝ} {M : ℕ} (hρ : ∀ t, ‖σ (ρ t : F)‖ = 1)
    (hχ : ∀ i, ‖eval₂Hom σ (manyEntries m B) (χ i)‖ ≤ H)
    (hq : ∀ i, ‖eval₂Hom σ (manyEntries m B) (q₀ i)‖ ≤ Q)
    (hg : ∀ t, ‖m (.inr t)‖ ≤ G)
    (hd : ∀ r : ℕ, r ≤ M → ‖(r.factorial : K)⁻¹‖ ≤ D^r) (hk : (∑ i, k i) ≤ M) :
    ‖eval₂Hom σ (manyEntries m B)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k)‖ ≤
      (max 1 (max H (max Q G)) * max 1 D)^M := by
  simpa only [max_eq_right (le_max_left (1:ℝ) (max H (max Q G)))] using
    finalJetTorusPolynomial_eval_bound curve u₀ n₀ row col χ q₀ e a ρ k σ m B hρ
      (finalJetTorusWeight_eval_bound curve u₀ n₀ row col χ q₀ e a σ m B hχ hq hg) hd hk

#print axioms finalJetTorusPolynomial_actual_bound
end Q484.Signed.Direct
