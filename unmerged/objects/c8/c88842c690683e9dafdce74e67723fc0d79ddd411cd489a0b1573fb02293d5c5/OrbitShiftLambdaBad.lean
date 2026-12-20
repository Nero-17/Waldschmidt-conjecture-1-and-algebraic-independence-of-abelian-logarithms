import Q484.HeightFull.AbscissaSingle
import Q484.HeightFull.AbscissaCanonical
namespace Q484.HeightFull
open Q484.Local Q484.AddChange NumberField Module Finset
variable {F B I : Type} [Field F] [NumberField F] [AddCommGroup B]

noncomputable def badLambda (s : Finset (FinitePlace F)) (x : F) : ℝ :=
  ∑ v ∈ s, Real.log (max 1 (v x)) / 2 / finrank ℚ F

theorem badLambda_le (s : Finset (FinitePlace F)) (x : F) :
    badLambda s x ≤ affineHeight (fun _ : Unit => x) / 2 := by
  obtain ⟨f,a,hf,ha,hx,_,hc⟩ := abscissaSingle (x := x) le_rfl
  have h := hc s
  unfold coefficientCost at h
  have hh := le_trans (le_add_of_nonneg_right (sum_nonneg fun v _ =>
    mul_nonneg (by positivity : 0 ≤ (v.mult : ℝ) / finrank ℚ F) (ha v))) h
  refine le_trans ?_ (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_div]
  apply sum_le_sum
  intro v _
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr
    (max_le (Real.one_le_exp (hf v)) (hx v x rfl))

theorem badLambdaRow [Fintype I] {M : I → Type} [∀ i, Fintype (M i)]
    (s : Finset (FinitePlace F)) (H : B → ℝ) (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (para : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (R P : I → B) (D : ∀ i, M i → B) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (rel : ∀ i, N • P i = j • R i)
    (x : B → F) (C : ℝ)
    (height : ∀ y, affineHeight (fun _ : Unit => x y) ≤ 2 * H y + C) :
    (∑ i, badLambda s (x (P i))) +
      (∑ i, ∑ k, (badLambda s (x (P i - D i k)) + badLambda s (x (P i + D i k)))) ≤
    (∑ i, (H (R i) + C/2)) +
      (∑ i, ∑ k, (2 * H (R i) + 2 * H (D i k) + C)) := by
  have h (i : I) := (abscissaCanonical H nonneg scale para (0:B) hN hj (rel i)).1
  have b (y : B) := (badLambda_le s (x y)).trans
    (div_le_div_of_nonneg_right (height y) (by norm_num : (0:ℝ) ≤ 2))
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    linarith only [b (P i), h i]
  · refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    linarith only [b (P i - D i k), b (P i + D i k), para (P i) (D i k), h i]
#print axioms badLambdaRow
theorem badLambdaPure (s : Finset (FinitePlace F)) (H : B → ℝ)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (P : Bool × Fin 2 → B) {N : ℕ} (hN : 0 < N) (ht : ∀ i, N • P i = 0)
    (x : B → F) (C : ℝ)
    (height : ∀ i, affineHeight (fun _ : Unit => x (P i)) ≤ 2 * H (P i) + C) :
    (∑ i, badLambda s (x (P i))) ≤ 2 * C := by
  have hz : H 0 = 0 := by simpa using scale 0 0
  have bound (i : Bool × Fin 2) : badLambda s (x (P i)) ≤ C/2 := by
    have he := scale N (P i)
    rw [ht i,hz] at he
    have hp := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
    refine (badLambda_le s _).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    simpa [hp] using height i
  refine (sum_le_sum (s := univ) fun i _ => bound i).trans_eq ?_
  norm_num [Fintype.card_prod]
  <;> ring
#print axioms badLambdaPure
end Q484.HeightFull

