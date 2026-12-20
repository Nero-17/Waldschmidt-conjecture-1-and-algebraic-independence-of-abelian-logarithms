import Q484.Unnumbered.ATGFirstN6
namespace Q484.Unnumbered
open Real Filter Asymptotics

theorem realSpectrumScaleN6 (q : RealSpectrumN6) {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) (j : ℤ) :
    q.value ((2:ℝ)^j • C) = q.value C := by
  have bound (a : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
      q.value (a • M) ≤ q.value M := by
    simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one] using
      q.restrict (a • (1 : Matrix (Fin d) (Fin d) ℝ)) M (1 : Matrix (Fin d) (Fin d) ℝ)
  refine le_antisymm (bound _ _) ?_
  have back := bound ((2:ℝ)^j)⁻¹ ((2:ℝ)^j • C)
  rw [inv_smul_smul₀ (by positivity : (2:ℝ)^j ≠ 0)] at back
  exact back

theorem appBPriceFirstN6 {ι : Type} {l : Filter ι} (E B : ι → ℕ) {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ)
    (m lam : ι → ℕ) (hE : Tendsto E l atTop)
    (hm : (fun i => (m i : ℝ)) =o[l] (fun i => (E i : ℝ)))
    (hl : ∀ᶠ i in l, Δ * lam i < δ * E i / 4)
    (U : ι → Type*) (Z W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ terms : ℕ, 0 < terms ∧ terms < 2^(m i + 1 + lam i) ∧
        sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E i : ℝ) - δ * E i + Δ * Real.logb 2 terms)) :
    ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ q : RealSpectrumN6, 2 * (log (q.value C) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2) := by
  apply atgFirstN6 E B U Z W
  have big : Tendsto (fun i => (E i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hE
  filter_upwards [first, hl, hm.def (show 0 < δ / (8*Δ) by positivity),
    big.eventually (eventually_ge_atTop (8*Δ/δ))] with i hi hlam small large
  intro u
  obtain ⟨C,G,L,eq,hC,hG,hL,save⟩ := hi u
  refine ⟨C,G,L,eq,hC,hG,hL,fun hn => ?_⟩
  obtain ⟨terms,ht,lt,hprice⟩ := save hn
  have hlog : Real.logb 2 terms ≤ (m i:ℝ) + 1 + lam i := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_add, Real.rpow_natCast]
    exact_mod_cast lt.le
  have hsmall : (m i:ℝ) ≤ δ / (8*Δ) * (E i:ℝ) := by
    simpa only [Real.norm_eq_abs, Nat.abs_cast] using small
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 8*Δ)] at hsmall
  have hlarge := (div_le_iff₀ hδ).mp large
  exact hprice.trans (by linarith only [hsmall,hlarge,hlam,mul_le_mul_of_nonneg_left hlog hΔ.le])

#print axioms appBPriceFirstN6
end Q484.Unnumbered
