import JWGeoLambda
import JUGeoWeight
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

theorem JXGeo_mass (K : Type) [Field K] [NumberField K] :
    (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K) = 1 := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hn]

theorem JXGeo_selected (K : Type) [Field K] [NumberField K] (S : Finset (InfinitePlace K))
    (P q D a ν t : ℝ) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hm : D ^ (-a) ≤ ∑ w ∈ S, (w.mult : ℝ) / finrank ℚ K)
    (hcost : 2 * q * Real.log 2 + t * Real.log ν +
      ballThreshold K ≤ D ^ (-a) * P / 3 * Real.log 2) :
    q * Real.log 2 + t * Real.log ν + ballThreshold K ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K *
        Real.log ((2 : ℝ) ^ (if w ∈ S then P / 3 else -q)) := by
  refine le_trans ?_ (selectedDiscLower S
    (fun w => (w.mult : ℝ) / finrank ℚ K) P q D a hP hq
    (by intro w; positivity) (JXGeo_mass K) hm)
  linarith only [hcost]

theorem JXGeo_lambda_uniform (h : FanWan52)
    (K : Type) [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (u : FinitePlace K) (ξ₀ a : K)
    (e : FinitePlace K → ℤ)
    (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hval : ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v))
    (A : ℝ) (hA : 0 ≤ A)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ A) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧
      (∀ v ∈ s, v (x - (if v = u then ξ₀ * a else 0)) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v)) ∧
      (∀ w : InfinitePlace K, ‖w.embedding x‖ ≤ Real.exp A) ∧
      ∀ w : InfinitePlace K, max 0 (Real.log ‖w.embedding x‖) ≤ A := by
  obtain ⟨x, ho, hi, hw, hlog⟩ := JWGeo_lambda_arch_log h K s u ξ₀ a
    (fun _ => Real.exp A) e q hq hval (fun _ => A) (fun _ => le_rfl)
    (fun _ => Real.exp_pos A) (by
      simp only [Real.log_exp, ← Finset.sum_mul, JXGeo_mass K, one_mul]
      exact ht)
  exact ⟨x, ho, hi, hw, fun w => (hlog w).trans_eq (max_eq_right hA)⟩
#print axioms JXGeo_lambda_uniform
end Q484.Refs25
