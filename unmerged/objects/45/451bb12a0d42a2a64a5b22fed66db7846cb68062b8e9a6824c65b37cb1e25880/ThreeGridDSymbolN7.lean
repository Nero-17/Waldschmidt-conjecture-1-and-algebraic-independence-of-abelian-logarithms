import Q484.MixedSlots.ThreeGridReceiveShearsN6
import Q484.FourierCut.NodeSymbolBound
namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal Q484.FourierCut MvPolynomial
open scoped Matrix Classical
set_option maxHeartbeats 1800000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem threeGridDShearN7 (z : Fin 5 → ℂ) {R : ℝ} (hr : 1 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ R) : ∀ a b, ‖fiveShears z a b‖ ≤ 16 * R^5 := by
  have h0 : 0 ≤ R := zero_le_one.trans hr
  have up (i : Fin 5) : ∀ a b, ‖upperShear (z i) a b‖ ≤ R := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [upperShear, hr, hz i, h0]
  have lo (i : Fin 5) : ∀ a b, ‖lowerShear (z i) a b‖ ≤ R := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [lowerShear, hr, hz i, h0]
  have step {P Q : M₂} {B : ℝ} (hp : ∀ a b, ‖P a b‖ ≤ B)
      (hq : ∀ a b, ‖Q a b‖ ≤ R) (a b : Fin 2) : ‖(P * Q) a b‖ ≤ 2 * (B * R) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add <;> rw [norm_mul] <;>
      exact mul_le_mul (hp _ _) (hq _ _) (norm_nonneg _) ((norm_nonneg _).trans (hp 0 0))
  intro a b
  exact (step (step (step (step (up 0) (lo 1)) (up 2)) (lo 3)) (up 4) a b).trans_eq (by ring)

theorem threeGridDSymbolN7 {I J L : Type} [Fintype I] [Fintype J] [Field L] [Algebra L ℂ]
    {d : ℕ} (e : Coord I J ≃ Fin d) (D : Matrix (Fin d) (Fin d) ℂ)
    {B : ℝ} (hd : ∀ a b, ‖D a b‖ ≤ B)
    {sz : ℕ} (x : Label I J × Fin 5 → Fin sz) :
    let ev := eval₂Hom (algebraMap L ℂ) (fun a => (((x a).val : ℤ) : ℂ))
    let M := (D * (receivePolynomial e (receiveShears L)).map ev)ᵀ
    ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤
      (d:ℝ) * (d * (B * (16 * ((sz:ℝ)+1)^5))) := by
  intro ev M i
  let R := (sz:ℝ)+1
  have hr : 1 ≤ R := by unfold R; simp
  let z := fun a => (((x a).val : ℤ) : ℂ)
  have hz (a) : ‖z a‖ ≤ R := by
    have h : ((x a).val : ℝ) ≤ sz := by exact_mod_cast (x a).isLt.le
    simp only [z, Int.cast_natCast, Complex.norm_natCast]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have bound (u v : Fin d) :
      ‖((receivePolynomial e (receiveShears L)).map ev) u v‖ ≤ 16 * R^5 := by
    change ‖((receivePolynomial e (receiveShears L)).map (eval₂Hom (algebraMap L ℂ) z)) u v‖ ≤ _
    rw [receiveShears_map, receiveMatrix, Matrix.of_apply]
    have one : 1 ≤ 16 * R^5 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr)
    have zero : 0 ≤ 16 * R^5 := zero_le_one.trans one
    rcases e.symm u with p | ⟨l,a⟩ <;> rcases e.symm v with q | ⟨m,b⟩
    · simpa using one
    · simpa using zero
    · simpa using zero
    · by_cases h : l = m
      · simpa [h] using threeGridDShearN7 (fun j => z (m,j)) hr (fun j => hz (m,j)) a b
      · simpa [h] using zero
  rw [Finset.sum_mul]
  have hp : 0 < 2 * Real.pi := by positivity
  have row (j : Fin d) : ‖symbolDirections M i j‖ * (2 * Real.pi) ≤
      (d:ℝ) * (B * (16 * R^5)) := by
    rw [symbolDirections, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two,
      div_mul_cancel₀ _ hp.ne']
    unfold M
    rw [Matrix.transpose_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, B * (16 * R^5) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_mul (hd j k) (bound k i) (norm_nonneg _) ((norm_nonneg _).trans (hd j k))
      _ = _ := by simp
  exact (Finset.sum_le_sum (fun j _ => row j)).trans_eq (by simp [R])

#print axioms threeGridDShearN7
#print axioms threeGridDSymbolN7
end Q484.Crystal.NeroFirstCopy

