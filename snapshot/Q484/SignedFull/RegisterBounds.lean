import Q484.HeightGrid.OrbitSampled
import Q484.Upper.PolyWordEval

namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare
open Q484.Height Q484.Crystal Q484.Readout Q484.Compression Q484.Tensor Matrix MvPolynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {K X Ξ D W Y : Type} [Field K] [CharZero K] [Fintype X] [DecidableEq X]
    (σ : K →ₐ[ℚ] ℂ)

theorem cm_raw_output_bound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    (scale : K) (out : Word I J r → Matrix Y X K)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    {frame mass scaleBound outBound R : ℝ}
    (hf : 0 ≤ frame)
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k l‖ ≤ frame)
    (hy : ‖y‖ ≤ mass) (hs : ‖σ scale‖ ≤ scaleBound)
    (ho : ∀ b l j, ‖σ (out b l j)‖ ≤ outBound)
    (hR : (Fintype.card (Word I J r) : ℝ) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) * mass * (scaleBound * outBound)) ≤ R)
    (l : Y) (j : X) :
    ‖wordEndpoint row col r a U n hn Ω hτ i (fun b => σ scale • (out b).map σ) y l j‖ ≤ R := by
  let T := tensorAction (2*r)
    (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some i)) n hn Ω U hτ)⁻¹)
  have hT : ‖T‖ ≤ (Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) :=
    inverse_node_bound row col n hn Ω U hτ hU r L a i frame hf hf'
  rw [wordEndpoint, Matrix.sum_apply]
  apply le_trans _ hR
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro b _
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul]
  exact mul_le_mul ((norm_le_pi_norm (T y) b).trans
    ((T.le_opNorm y).trans (mul_le_mul hT hy (norm_nonneg _) (by positivity))))
    (mul_le_mul hs (ho b l j) (norm_nonneg _) ((norm_nonneg _).trans hs))
    (by positivity) (mul_nonneg (by positivity) ((norm_nonneg _).trans hy))

omit [Fintype X] [DecidableEq X] in
theorem cm_raw_input_bound (input : Matrix X Y K) {B R : ℝ}
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B) (h : B ≤ R) (i : X) (j : Y) :
    ‖input.map σ i j‖ ≤ R := (hi i j).trans h

omit [Fintype X] [DecidableEq X] in
theorem cm_raw_letter_bound (base : Ξ → D → Matrix X X K)
    (coef : Ξ → D → MvPolynomial W K) (S : Finset D) (node : W → K)
    {A B : ℝ} (ha : 0 ≤ A)
    (hc : ∀ q d, d ∈ S → ‖σ (eval node (coef q d))‖ ≤ A)
    (hb : ∀ q d, d ∈ S → ∀ i j, ‖σ (base q d i j)‖ ≤ B) (q : Ξ) (i j : X) :
    ‖σ (sampledLetters base coef S node q i j)‖ ≤ S.card * (A * B) := by
  simp only [sampledLetters, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc q d hd) (hb q d hd i j) (norm_nonneg _) ha

private theorem raw_block_bound (V : Ξ → Matrix X X ℂ)
    (w : List Ξ) {b : ℝ} (h : ∀ a ∈ w, ∀ i j, ‖V a i j‖ ≤ b) (i j : X) :
    ‖(w.map V).prod i j‖ ≤ ((Fintype.card X : ℝ) * b)^w.length := by
  induction w generalizing i j with
  | nil => by_cases he : i = j <;> simp [he]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    exact (productEntry_norm_le (h a (by simp))
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))) i j).trans (by apply le_of_eq; ring)


theorem cm_raw_action_bound {m s : ℕ} (base : Ξ → D → Matrix X X K)
    (coef : Ξ → D → MvPolynomial W K) (S : Finset D) (node : W → K)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (J : Finset ℕ)
    {L : ℕ} {A B E δ R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ q i j, ‖σ (sampledLetters base coef S node q i j)‖ ≤ A)
    (hw : ∀ t j, j ∈ J → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ E)
    (hlen : ∀ t j, j ∈ J → (digits t (u t j)).length ≤ L)
    (hR : J.card * (B * (max 1 ((Fintype.card X : ℝ) * A))^L) + E + δ ≤ R)
    (t : Fin (m*s) × Bool) (i j : X) :
    ‖(((∑ l ∈ J, (C (w t l) : MvPolynomial W K) • sampledOps (weightedLetters base coef S) digits u t l) +
      (c t).map C).map (eval node)).map σ i j‖ + δ ≤ R := by
  apply le_trans _ hR
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_sum, map_mul, eval_C]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ (hc t i j))) le_rfl
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l h => ?_)
  rw [norm_mul]
  refine mul_le_mul (hw t l h) ?_ (norm_nonneg _) hb
  let letters := fun q => (sampledLetters base coef S node q).map σ
  have he : ((sampledOps (weightedLetters base coef S) digits u t l).map (eval node)).map σ.toRingHom =
      ((digits t (u t l)).map letters).prod := by
    rw [sampledOps,polyWordMap,polyWordMap]
    simp only [weightedLetters_eval]
    rfl
  change ‖(((sampledOps (weightedLetters base coef S) digits u t l).map (eval node)).map σ.toRingHom) i j‖ ≤ _
  rw [he]
  refine (raw_block_bound letters _ (b := A) (fun q _ => hl q) i j).trans ?_
  exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (hlen t l h))

end Q484.Signed
