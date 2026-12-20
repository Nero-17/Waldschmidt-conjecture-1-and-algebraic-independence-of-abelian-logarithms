import Q484.Local.ReceivingProduct

namespace Q484.Mixed
open Q484.Local Q484.Criterion MvPolynomial
open scoped Classical
variable {F L V I : Type} [Field F] [NormedField L] [IsUltrametricDist L] [Fintype I]
    (σ : F →+* L) (x : V → L) (π : Equiv.Perm I)
    (raw : Matrix I I (MvPolynomial V F)) (trim : Matrix I I F)

theorem trimSample_eval (i j : I) :
    ((((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π trim).map σ) i j =
      eval x (MvPolynomial.map σ ((raw * trim.map C : Matrix I I (MvPolynomial V F)) (π i) (π j))) := by
  change _ = eval x (MvPolynomial.map σ
    ((waveShear π (raw * trim.map C : Matrix I I (MvPolynomial V F))) i j))
  rw [← waveShear_polynomial]
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, map_C, eval_C]

theorem trimSample_radius {B R : ℝ} (hb : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ R)
    (hc : ∀ i j m, ‖σ (((raw * trim.map C : Matrix I I (MvPolynomial V F)) i j).coeff m)‖ ≤ B)
    (i j : I) :
    ‖((((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π trim).map σ) i j‖ ≤
      B * (max 1 R)^((raw * trim.map C : Matrix I I (MvPolynomial V F)) (π i) (π j)).totalDegree := by
  rw [trimSample_eval, MvPolynomial.eval_eq]
  let P := (raw * trim.map C : Matrix I I (MvPolynomial V F)) (π i) (π j)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro m hm
  have hd : ∑ a ∈ m.support, m a ≤ P.totalDegree :=
    le_totalDegree (show m ∈ P.support by
      simpa only [P, support_map_of_injective _ σ.injective] using hm)
  rw [norm_mul, coeff_map, norm_prod]
  refine mul_le_mul (hc (π i) (π j) m) ?_ (by positivity) hb
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_left (1:ℝ) R) hd)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hx a).trans (le_max_right _ _)) _

theorem trimSample_unit {B : ℝ} (hb : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hc : ∀ i j m, ‖σ (((raw * trim.map C : Matrix I I (MvPolynomial V F)) i j).coeff m)‖ ≤ B)
    (i j : I) :
    ‖((((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π trim).map σ) i j‖ ≤ B := by
  simpa only [max_self, one_pow, mul_one] using trimSample_radius σ x π raw trim hb hx hc i j

theorem trimSample_degree {B R : ℝ} {D : ℕ} (hb : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ R)
    (hc : ∀ i j m, ‖σ (((raw * trim.map C : Matrix I I (MvPolynomial V F)) i j).coeff m)‖ ≤ B)
    (hd : ∀ i j, (raw i j).totalDegree ≤ D) (i j : I) :
    ‖((((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) *
      (waveShear π trim).map σ) i j‖ ≤ B * (max 1 R)^D :=
  (trimSample_radius σ x π raw trim hb hx hc i j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left (1:ℝ) R)
      (factorDegree raw trim hd (π i) (π j))) hb)

#print axioms trimSample_degree
#print axioms trimSample_unit
end Q484.Mixed
