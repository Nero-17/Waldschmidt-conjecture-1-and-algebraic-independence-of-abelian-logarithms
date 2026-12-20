import Q484.QuantFull.GridCorrected
import Q484.Readout.NodeEval

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Quant Q484.Stopping MvPolynomial Filter
open scoped Matrix Classical
set_option maxHeartbeats 3000000
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u d : ℕ} {E : ℝ} {z : ι → K}

private theorem jetSize (x : QuantitativeInput r u E z) (k D : ℕ) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ n, coeffHeight (x.f n) ≤ (m:ℝ) →
    ∀ y : ι → ℂ, ‖y‖ ≤ (m:ℝ)^D → ∀ w : Fin k → Letter ι,
    ‖aeval y (jetTensor k (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
      (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w)‖ ≤ (m:ℝ)^b := by
  let pol := fun j : ↥x.anchors × (Fin k → Letter ι) =>
    ∏ i, ((jetPolynomial ι).adjugate *ᵥ
      (fun t => C ((jetMatrix (fun i => (j.1.val i : ℚ)) *ᵥ jetDirection ι ℚ) t))) (j.2 i)
  let top := fun w : Fin k → Letter ι => ∏ i, (C (jetDirection ι ℚ (w i)) : MvPolynomial ι ℚ)
  choose t ht using fun w => nodeEval_polynomial_bound (top w) D
  choose s hs using fun j => nodeEval_polynomial_bound (pol j) D
  obtain ⟨l,hl⟩ := node_growth_uniform k 1 (1 : Matrix ι ι ℂ) 0 r (D+1)
  let a := max (Finset.univ.sup t) (l + Finset.univ.sup s)
  refine ⟨a+1, ?_⟩
  filter_upwards [eventually_all.mpr ht, eventually_all.mpr hs, hl,
    eventually_ge_atTop 2] with m htop hpol hratio hm
  intro n hH y hy w
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m := by linarith
  have hD : (m:ℝ) ≤ (m:ℝ)^(D+1) := by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ D+1 by omega)
  have ratio := (hratio _ (x.hf n).2 (fun i => (coeffHeight_bound _ i).trans (hH.trans hD))
    _ (x.hne n) y (hy.trans (pow_le_pow_right₀ h1 (Nat.le_succ _)))).2
  let j : ↥x.anchors × (Fin k → Letter ι) := (⟨x.a n,x.ha n⟩,w)
  let f := MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)
  have cast : algebraMap ℚ ℂ (aeval (fun i => (x.a n i : ℚ)) f) =
      aeval (fun i => (x.a n i : ℂ)) f := by
    have h : (Algebra.ofId ℚ ℂ).comp (aeval (fun i => (x.a n i : ℚ))) =
        aeval (fun i => (x.a n i : ℂ)) := by ext i; simp
    exact DFunLike.congr_fun h f
  change ‖aeval y (top w - (f * C ((aeval (fun i => (x.a n i : ℚ)) f)⁻¹)) * pol j)‖ ≤ _
  rw [map_sub, map_mul, map_mul, aeval_C, map_inv₀, cast, ← div_eq_mul_inv]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have ht' := (htop w y hy).trans (pow_le_pow_right₀ h1
    ((Finset.le_sup (f := t) (Finset.mem_univ w)).trans (le_max_left _ (l + Finset.univ.sup s))))
  have hs' : (m:ℝ)^l * (m:ℝ)^(s j) ≤ (m:ℝ)^a := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 ((Nat.add_le_add_left (Finset.le_sup (f := s)
      (Finset.mem_univ j)) l).trans (le_max_right ..))
  refine (add_le_add ht' ((mul_le_mul ratio (hpol j y hy) (norm_nonneg _) (by positivity)).trans hs')).trans ?_
  rw [pow_succ, ← mul_two]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end Q484.QuantTheta
