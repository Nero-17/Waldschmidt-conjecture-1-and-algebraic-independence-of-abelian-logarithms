import Q484.Quant.Corollary

namespace Q484.QuantTheta
open Q484.Quant MvPolynomial

variable {ι K J : Type*} [Field K] [CharZero K]

/-- No loss from the number of monomials at an ultrametric place. -/
theorem integralEvalRadius (g : MvPolynomial ι K) {r : ℕ} (hg : g.totalDegree ≤ r)
    (hi : ∀ m, IsIntegral ℤ (g.coeff m))
    {M : Type*} [NormedField M] [IsUltrametricDist M] (σ : K →+* M)
    (x : ι → M) {R : ℝ} (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    ‖eval x (MvPolynomial.map σ g)‖ ≤ R ^ r := by
  classical
  have h0 := zero_le_one.trans hR
  rw [MvPolynomial.eval_eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg h0 r)
  intro m hm
  have hd : ∑ i ∈ m.support, m i ≤ r :=
    (le_totalDegree (show m ∈ g.support by
      simpa only [support_map_of_injective g σ.injective] using hm)).trans hg
  rw [norm_mul, coeff_map, norm_prod]
  refine (mul_le_of_le_one_left (by positivity)
    (integral_norm_le_one (map_isIntegral_int σ (hi m)))).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ hR hd)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

/-- One integer works for a finite family, simultaneously at all embeddings.
The size uses the actual supports, allowing sparse or zero polynomials. -/
theorem simultaneousClear [Fintype J] (f : J → MvPolynomial ι K)
    {r d : ℕ} {H : ℝ} (hH : 1 ≤ H) (hr : ∀ j, (f j).totalDegree ≤ r)
    (hw : ∀ j m, m ∈ (f j).support → WeilHeightLE ((f j).coeff m) H d) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ H ^ (d * ∑ j, (f j).support.card) ∧
      ∀ j, let g := C (D : K) * f j
           g.totalDegree ≤ r ∧
           (∀ m, IsIntegral ℤ (g.coeff m)) ∧
           (∀ (σ : K →+* ℂ) m, ‖σ (g.coeff m)‖ ≤ (D : ℝ) * H ^ d) ∧
           ∀ {M : Type*} [NormedField M] [IsUltrametricDist M] (σ : K →+* M)
             (x : ι → M) {R : ℝ}, 1 ≤ R → (∀ i, ‖x i‖ ≤ R) →
             ‖eval x (MvPolynomial.map σ g)‖ ≤ R ^ r := by
  classical
  have h0 := zero_le_one.trans hH
  choose b hb hsize hint using fun j => commonDenominator (f j) (H ^ d)
    (pow_nonneg h0 d) (fun m hm => (weilHeightBounds hH (hw j m hm)).1)
  let D := ∏ j, b j
  refine ⟨D, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hb j)), ?_, ?_⟩
  · unfold D
    rw [Nat.cast_prod, pow_mul, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => hsize j
  intro j g
  have hg : g.totalDegree ≤ r :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hr j)
  have hi (m : ι →₀ ℕ) : IsIntegral ℤ (g.coeff m) := by
    obtain ⟨a, ha⟩ : b j ∣ D := Finset.dvd_prod_of_mem b (Finset.mem_univ j)
    have ha' : IsIntegral ℤ (a : K) := by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (a : ℤ)))
    have hj := hint j m
    rw [coeff_C_mul] at hj
    unfold g
    rw [coeff_C_mul, ha, Nat.cast_mul, mul_comm (b j : K), mul_assoc]
    exact ha'.mul hj
  refine ⟨hg,hi,?_,?_⟩
  · intro σ m
    unfold g
    rw [coeff_C_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases hm : m ∈ (f j).support
    · exact (weilHeightBounds hH (hw j m hm)).2 σ
    · have hz : (f j).coeff m = 0 := by simpa [mem_support_iff] using hm
      rw [hz, map_zero, norm_zero]
      exact pow_nonneg h0 _
  · intro M _ _ σ x R hR hx
    exact integralEvalRadius g hg hi σ x hR hx

#print axioms simultaneousClear
end Q484.QuantTheta
