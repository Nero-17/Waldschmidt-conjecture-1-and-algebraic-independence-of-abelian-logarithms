import Q484.Local.CoefficientHeight

namespace Q484.HeightFull
open NumberField Q484.Local

variable {F J : Type*} [Field F] [NumberField F] [Fintype J]

noncomputable def lambdaFinite (x : J → F) (v : FinitePlace F) : ℝ :=
  ∑ j, Real.log (max 1 (v (x j))) / 2

noncomputable def lambdaInfinite (x : J → F) (v : InfinitePlace F) : ℝ :=
  ∑ j, Real.log (max 1 ‖v.embedding (x j)‖) / 2

private theorem lambdaBound (u : J → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ j, u j ≤ Real.exp B) :
    (∑ j, Real.log (max 1 (u j)) / 2) ≤ (Fintype.card J : ℝ) / 2 * B := by
  calc
    _ ≤ ∑ _j : J, B / 2 := by
      refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by norm_num)
      exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mpr
        (max_le (Real.one_le_exp_iff.mpr hb) (hu j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem abscissaLambda (x : J → F) {D : ℝ}
    (h : jointEnvelope (fun z => ∃ j, x j = z) D) :
    (∀ v, 0 ≤ lambdaFinite x v) ∧ (∀ v, 0 ≤ lambdaInfinite x v) ∧
    ∀ s, coefficientCost s (lambdaFinite x) (lambdaInfinite x) ≤
      (Fintype.card J : ℝ) / 2 * D := by
  obtain ⟨f,g,hf,hg,fin,arch,cost⟩ := h
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Real.log_nonneg (le_max_left _ _)) (by norm_num),
    fun _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Real.log_nonneg (le_max_left _ _)) (by norm_num), ?_⟩
  intro s
  let M := (Fintype.card J : ℝ) / 2
  calc
    _ ≤ coefficientCost s (fun v => M * f v) (fun v => M * g v) := by
      apply add_le_add
      · refine Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right ?_ (by positivity)
        exact lambdaBound (fun j => v (x j)) (hf v) (fun j => fin v _ ⟨j,rfl⟩)
      · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact lambdaBound (fun j => ‖v.embedding (x j)‖) (hg v) (fun j => arch v _ ⟨j,rfl⟩)
    _ = M * coefficientCost s f g := by
      simp only [coefficientCost, mul_add, Finset.mul_sum, mul_div_assoc, mul_left_comm M]
    _ ≤ M * D := mul_le_mul_of_nonneg_left (cost s) (by unfold M; positivity)

#print axioms abscissaLambda
end Q484.HeightFull
