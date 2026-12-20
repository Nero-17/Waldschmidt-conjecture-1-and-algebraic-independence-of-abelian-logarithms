import Q484.Local.CommonApproximant
import Q484.Local.MarkedBudget
import Q484.Local.ReceivingApprox
namespace Q484.Local
open NumberField Module
variable {F : Type} [Field F] [NumberField F] {t c : ℕ}
theorem chosenApproxFinite (ℓ : ℕ) (U : Matrix (Fin c) (Fin t) F)
    (bad : FinitePlace F → Finset (Fin t)) (M : FinitePlace F → ℝ) (B : ℕ)
    (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - U h j) ≤
      (l ((ℓ : F) ^ B))⁻¹ / M l)
    (l : FinitePlace F) (i : Fin c) (j : Fin t) :
    l (U i j) ≤ max (l ((t.factorial : F)^c))⁻¹ ((l ((ℓ : F)^B))⁻¹ / M l) := by
  have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
  have hi : ∀ z : ℤ, l (z : F) ≤ 1 := by
    intro z
    exact hna.apply_intCast_le_one (by simp) (map_one l) (fun a => l.val.map_neg a)
  let a := rowLagrange (rowNode F) (bad l) c i j
  have h := hna a (-(a - U i j))
  rw [show l (-(a - U i j)) = l (a - U i j) from l.val.map_neg _, ← sub_eq_add_neg, sub_sub_cancel] at h
  exact h.trans (max_le_max (rowLagrange_finite_bound (bad l) c (hc l) i j l.val hi)
    (hv l i j))


theorem chosenRadiusBudget (ℓ : ℕ) (hℓ : 0 < ℓ) (r : Finset (FinitePlace F))
    (Mf : FinitePlace F → ℝ) (Ma : InfinitePlace F → ℝ)
    (B : ℕ) (C : ℝ) (hf : ∀ l, 0 < Mf l)
    (hs : ∀ l : FinitePlace F, l ∉ r → l ((ℓ : F)^B) = 1)
    (hc : coefficientCost r (fun l => Real.log (Mf l)) (fun l => Real.log (Ma l)) ≤ C)
    (hb : ballThreshold F + C ≤ B * Real.log ℓ) :
    ballThreshold F ≤ (∑ l : InfinitePlace F, (l.mult : ℝ) / finrank ℚ F * Real.log (Ma l)⁻¹) +
      ∑ l ∈ r, Real.log ((l ((ℓ : F)^B))⁻¹ / Mf l) / finrank ℚ F := by
  have h := finite_integer_binary_cost (K := F) (ℓ^B) (by positivity) r
    (by simpa using hs)
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at h
  have hlog := (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp h
  rw [Finset.sum_div] at hlog
  have eq (l : FinitePlace F) :
      Real.log ((l ((ℓ : F)^B))⁻¹ / Mf l) / finrank ℚ F =
        -Real.log (l ((ℓ : F)^B)) / finrank ℚ F - Real.log (Mf l) / finrank ℚ F := by
    rw [Real.log_div (inv_ne_zero ((map_ne_zero l).mpr (pow_ne_zero B (Nat.cast_ne_zero.mpr hℓ.ne')))) (hf l).ne',
      Real.log_inv, sub_div]
  simp only [eq, Finset.sum_sub_distrib, Real.log_inv, mul_neg, Finset.sum_neg_distrib] 
  unfold coefficientCost at hc
  simp only [neg_div, Finset.sum_neg_distrib] at hlog ⊢
  linarith

end Q484.Local


namespace Q484.Local
open NumberField Module
variable {F : Type} [Field F] [NumberField F] {t : ℕ}
theorem chosenCommonApproximant (ℓ : ℤ) (hℓ : ℓ ≠ 0) (fw : fullBallApproximation F) (r : Finset (FinitePlace F))
    (badf : FinitePlace F → Finset (Fin t)) (bada : InfinitePlace F → Finset (Fin t))
    (Mf : FinitePlace F → ℝ) (Ma : InfinitePlace F → ℝ) (B c : ℕ)
    (hs : ∀ l ∉ r, badf l = ∅)
    (hr : ∀ (l : FinitePlace F), l ∉ r → (l ((ℓ : F)^B))⁻¹ / Mf l = 1)
    (hv : ∀ (l : FinitePlace F), l ∈ r → ∃ x : F, x ≠ 0 ∧ l x = Mf l)
    (ha : ∀ l, 0 < Ma l)
    (budget : ballThreshold F ≤
      (∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F * Real.log ((Ma w)⁻¹)) +
        ∑ v ∈ r, Real.log ((v ((ℓ : F)^B))⁻¹ / Mf v) / finrank ℚ F) :
    ∃ V : Matrix (Fin c) (Fin t) F,
      (∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (badf l) c h j - V h j) ≤
        (l ((ℓ : F) ^ B))⁻¹ / Mf l) ∧
      ∀ (l : InfinitePlace F) h j, ‖rowLagrange (rowNode ℂ) (bada l) c h j -
        l.embedding (V h j)‖ ≤ (Ma l)⁻¹ := by
  classical
  have hval (l : FinitePlace F) (hl : l ∈ r) :
      ∃ b : F, b ≠ 0 ∧ l b = (l ((ℓ : F)^B))⁻¹ / Mf l := by
    obtain ⟨x,hx,h⟩ := hv l hl
    refine ⟨((ℓ : F)^B)⁻¹ / x, div_ne_zero (inv_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hℓ))) hx, ?_⟩
    rw [map_div₀, map_inv₀, h]
  have hentry (h : Fin c) (j : Fin t) := fw r
    (fun l => rowLagrange (rowNode F) (badf l) c h j)
    (fun l => (l ((ℓ : F)^B))⁻¹ / Mf l)
    (fun l => rowLagrange (rowNode ℝ) (bada l) c h j)
    (fun l => (Ma l)⁻¹) hval (fun l => inv_pos.mpr (ha l)) budget
  choose V hout hfin hinf using hentry
  refine ⟨Matrix.of V, ?_, ?_⟩
  · intro l h j
    rw [Matrix.of_apply]
    by_cases hl : l ∈ r
    · exact (l.val.map_sub _ _).le.trans (hfin h j l hl)
    · rw [hs l hl, hr l hl]
      simpa only [rowLagrange, Matrix.of_apply, Finset.notMem_empty, if_false, zero_sub,
        show ∀ x : F, l (-x) = l x from fun x => l.val.map_neg x] using hout h j l hl
  · intro l h j
    rw [Matrix.of_apply, norm_sub_rev, ← rowLagrange_ofReal]
    exact hinf h j l

end Q484.Local

