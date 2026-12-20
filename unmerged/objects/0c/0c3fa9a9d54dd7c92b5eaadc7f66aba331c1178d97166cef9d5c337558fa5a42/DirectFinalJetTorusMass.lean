import Q484.MixedFull.TorusJetPolynomial
import Q484.HeightComplex.GridNodeMass

namespace Q484.Signed.Direct
open MvPolynomial Q484.Smooth Q484.Mixed Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
variable {I T V F : Type} [Field F] [CharZero F] [Fintype I] [Fintype T]
  (σ : F →ₐ[ℚ] ℂ) {j N d J : ℕ}

theorem jetTorusLinearMass (a : T → ℤ) (P : T → MvPolynomial V F)
    {H : ℝ} (hp : ∀ i, nodeMass σ 1 (P i) ≤ H) :
    nodeMass σ 1 (∑ i, C (a i : F) * P i) ≤ (∑ i, |(a i : ℝ)|)*H := by
  rw [gridNodeSimplex,map_sum,Finset.sum_mul]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← gridNodeSimplex]
  refine (gridNodeMul σ _ _).trans (mul_le_mul ?_ (hp i) (nodeMass_pos₀ _ _ _) (abs_nonneg _))
  exact (gridNodeConst σ _).trans (by rw [map_intCast,Complex.norm_intCast])

private theorem jetDividedPowerMass (P : MvPolynomial V F) (n : ℕ)
    {H : ℝ} (hp : nodeMass σ 1 P ≤ H) :
    nodeMass σ 1 (P^n * C ((n.factorial : F)⁻¹)) ≤ H^n := by
  refine (gridNodeMul σ _ _).trans ((mul_le_of_le_one_right (nodeMass_pos₀ _ _ _) ?_).trans ?_)
  · refine (gridNodeConst σ _).trans ?_
    rw [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  · rw [gridNodeSimplex,map_pow]
    rw [gridNodeSimplex] at hp
    exact (simplexMass_pow _ _).trans (pow_le_pow_left₀ (simplexMass_nonneg _) hp _)

theorem jetCharacterMass (hn : 0 < N) (hj : j ≤ N) (ζ : T → Fˣ)
    (hζ : ∀ i, (ζ i : F)^N = 1) (a : T → ℤ) (h : ℕ) :
    nodeMass σ 1 (characterLayer I j N ζ a h) ≤ (∑ i, |(a i : ℝ)|)^h := by
  have unit (i : T) : ‖σ (ζ i : F)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow,← map_pow,hζ,map_one,norm_one,one_pow]
  have hr : ‖σ ((j : F)/(N : F))‖ ≤ 1 := by
    rw [map_div₀,map_natCast,map_natCast,norm_div,Complex.norm_natCast,
      Complex.norm_natCast,div_le_one (by positivity)]
    exact_mod_cast hj
  rw [characterLayer,expLayer]
  refine (gridNodeMul σ _ _).trans ((mul_le_of_le_one_left (nodeMass_pos₀ _ _ _) ?_).trans ?_)
  · refine (gridNodeConst σ _).trans ?_
    simp only [map_prod,map_zpow₀,norm_prod,norm_zpow,unit,one_zpow,Finset.prod_const_one,le_refl]
  · apply jetDividedPowerMass
    refine (gridNodeMul σ _ _).trans ((mul_le_of_le_one_left (nodeMass_pos₀ _ _ _)
      ((gridNodeConst σ _).trans hr)).trans ?_)
    have hx (i : I ⊕ T) : nodeMass σ 1 (X i) ≤ 1 := by
      rw [gridNodeSimplex,map_X]
      exact simplexMass_X _
    simpa [Fintype.sum_sum_type] using jetTorusLinearMass σ
      (Sum.elim (fun _ : I => (0:ℤ)) a) (fun i => X i) hx

theorem jetTorusProductMass (W : Fin d → MvPolynomial V F)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) {B : ℝ} (hB : 1 ≤ B)
    (hw : ∀ i, nodeMass σ 1 (W i) ≤ B) :
    nodeMass σ 1 (∏ i, W i ^ k i * C (((k i).factorial : F)⁻¹)) ≤ B^J := by
  rw [gridNodeSimplex,map_prod]
  refine (simplexMass_prod _ _).trans (le_trans ?_ (pow_le_pow_right₀ hB hk))
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) fun i _ => ?_
  rw [← gridNodeSimplex]
  exact jetDividedPowerMass σ _ _ (hw i)

theorem jetTorusMass (hn : 0 < N) (hj : j ≤ N) (ζ : T → Fˣ)
    (hζ : ∀ i, (ζ i : F)^N = 1) (a : T → ℤ) (W : Fin d → MvPolynomial (I ⊕ T) F)
    (k : Fin d → ℕ) (cut : ℕ) (hk : (∑ i, k i) ≤ J) {B : ℝ} (hB : 1 ≤ B)
    (hw : ∀ i, nodeMass σ 1 (W i) ≤ B) :
    nodeMass σ 1 (torusJetPolynomial I j N ζ a W k cut) ≤
      ((cut:ℝ)+1)*max 1 (∑ i, |(a i : ℝ)|)^cut * B^J := by
  unfold torusJetPolynomial jetCut
  refine (gridNodeMul σ _ _).trans (mul_le_mul ?_ ?_ (nodeMass_pos₀ _ _ _) (by positivity))
  · rw [gridNodeSimplex,map_sum]
    refine (simplexMass_sum _ _).trans ?_
    have he : ((cut:ℝ)+1)*max 1 (∑ i, |(a i : ℝ)|)^cut =
        ∑ _ ∈ Finset.range (cut+1), max 1 (∑ i, |(a i : ℝ)|)^cut := by simp
    rw [he]
    refine Finset.sum_le_sum fun h hh => ?_
    rw [← gridNodeSimplex]
    exact (jetCharacterMass σ hn hj ζ hζ a h).trans
      ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) h).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hh))))
  · exact jetTorusProductMass σ W k hk hB hw

#print axioms jetTorusMass
end Q484.Signed.Direct

