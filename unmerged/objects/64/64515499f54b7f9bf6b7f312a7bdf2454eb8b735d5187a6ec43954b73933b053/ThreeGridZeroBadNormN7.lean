import Q484.MixedFull.TrimSample
namespace Q484.Crystal.NeroFirstCopy
open Q484.Local MvPolynomial
open scoped Classical

theorem threeGridZeroBadNormN7 {F L V I : Type} [Field F] [NormedField L]
    [IsUltrametricDist L] (σ : F →+* L) (x : V → L) (π : Equiv.Perm I)
    (raw : Matrix I I (MvPolynomial V F)) (den : F) (hne : den ≠ 0)
    {R H : ℝ} {D : ℕ} (hx : ∀ a, ‖x a‖ ≤ R)
    (hc : ∀ i j m, ‖σ (den * (raw i j).coeff m)‖ ≤ 1)
    (hd : ∀ i j, (raw i j).totalDegree ≤ D)
    (budget : (max 1 R)^D ≤ ‖σ den‖ * (2 : ℝ)^H) (i j : I) :
    ‖(((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ (2 : ℝ)^H := by
  have hp : 0 < ‖σ den‖ := norm_pos_iff.mpr (fun h => hne (σ.injective (h.trans (map_zero σ).symm)))
  change ‖eval x (MvPolynomial.map σ (raw (π i) (π j)))‖ ≤ _
  rw [MvPolynomial.eval_eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro m hm
  have hm' : ∑ a ∈ m.support, m a ≤ D :=
    (le_totalDegree (show m ∈ (raw (π i) (π j)).support by
      simpa only [support_map_of_injective _ σ.injective] using hm)).trans (hd _ _)
  rw [norm_mul, coeff_map, norm_prod]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← norm_mul, ← map_mul]
  refine le_trans ?_ budget
  refine (mul_le_mul_of_nonneg_right (hc (π i) (π j) m) (by positivity)).trans ?_
  rw [one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_left (1:ℝ) R) hm')
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hx a).trans (le_max_right _ _)) _

theorem threeGridZeroBadPatchN7 {I L : Type} [NormedField L] (good : I → Prop)
    (left sample : Matrix I I L) {H scale : ℝ}
    (hl : ∀ i j, ‖left i j‖ ≤ (2 : ℝ)^H)
    (hs : ∀ i, ¬ good i → ∀ j, ‖sample i j‖ ≤ (2 : ℝ)^H)
    (ht : ∀ i, good i → ∀ j, ‖left i j - sample i j‖ ≤ (2 : ℝ)^(-40 * scale)) :
    let original := Matrix.of fun i j => if good i then left i j else sample i j
    (∀ i j, ‖original i j‖ ≤ (2 : ℝ)^H) ∧
    ∀ i j, ‖(original - sample) i j‖ ≤ (2 : ℝ)^(-40 * scale) := by
  intro original
  constructor
  · intro i j
    by_cases h : good i
    · simpa only [original, Matrix.of_apply, if_pos h] using hl i j
    · simpa only [original, Matrix.of_apply, if_neg h] using hs i h j
  · intro i j
    by_cases h : good i
    · simpa only [original, Matrix.sub_apply, Matrix.of_apply, if_pos h] using ht i h j
    · simp only [original, Matrix.sub_apply, Matrix.of_apply, if_neg h, sub_self, norm_zero]
      positivity

#print axioms threeGridZeroBadNormN7
#print axioms threeGridZeroBadPatchN7
end Q484.Crystal.NeroFirstCopy


