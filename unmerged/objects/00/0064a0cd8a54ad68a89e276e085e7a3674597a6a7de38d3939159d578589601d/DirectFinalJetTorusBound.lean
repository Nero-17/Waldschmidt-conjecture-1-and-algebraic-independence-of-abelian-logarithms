import Q484.SignedFull.DirectFinalJetTorus

namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal MvPolynomial
variable {I J S F K : Type} [Field F] [NormedField K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)

theorem finalJetTorusPolynomial_eval_bound (ρ : J → Fˣ) (k : Fin n → ℕ)
    (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    {W D : ℝ} {M : ℕ} (hρ : ∀ t, ‖σ (ρ t : F)‖ = 1)
    (hw : ∀ i, ‖eval₂Hom σ (manyEntries m B)
      (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i)‖ ≤ W)
    (hd : ∀ r : ℕ, r ≤ M → ‖(r.factorial : K)⁻¹‖ ≤ D^r) (hk : (∑ i, k i) ≤ M) :
    ‖eval₂Hom σ (manyEntries m B)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k)‖ ≤
      (max 1 W * max 1 D)^M := by
  let φ := eval₂Hom σ (manyEntries m B)
  have hc (x : F) : φ (C x) = σ x := by simp [φ]
  have hu : ‖φ (C (∏ t, (ρ t : F)^a t))‖ = 1 := by
    simp only [hc,map_prod,map_zpow₀,norm_prod,norm_zpow,hρ,one_zpow,Finset.prod_const_one]
  have hW := le_max_left (1:ℝ) W
  have hD := le_max_left (1:ℝ) D
  change ‖φ _‖ ≤ _
  unfold finalJetTorusPolynomial
  rw [map_mul,norm_mul,hu,one_mul,map_prod,norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hW hD) hk)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
  rw [map_mul,map_pow,hc,map_inv₀,map_natCast,norm_mul,norm_pow,mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hw i).trans (le_max_right _ _)) _) ?_
    (norm_nonneg _) (pow_nonneg (zero_le_one.trans hW) _)
  have hiM := (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi).trans hk
  refine (hd _ hiM).trans ?_
  by_cases h : k i = 0
  · simp [h]
  have h0 : 0 ≤ D := by
    simpa only [pow_one] using (norm_nonneg _).trans (hd 1 ((Nat.one_le_iff_ne_zero.mpr h).trans hiM))
  exact pow_le_pow_left₀ h0 (le_max_right _ _) _

#print axioms finalJetTorusPolynomial_eval_bound
end Q484.Signed.Direct
