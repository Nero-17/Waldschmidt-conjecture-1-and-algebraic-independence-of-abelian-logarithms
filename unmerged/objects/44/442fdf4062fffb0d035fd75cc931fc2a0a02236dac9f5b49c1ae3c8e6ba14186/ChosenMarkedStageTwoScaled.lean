import Q484.HeightFull.ChosenStopScale
import Q484.General.Dimension
import Q484.Stopping.RankTransfer
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Filter Module
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [Nonempty I]
set_option maxHeartbeats 1800000
theorem markedTwoImagesScaled (r : ℕ) (hr : 0 < r) (row col : J → I) (e : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ) (hU : U.det ≠ 0) :
    let w := markNormalized row col e 1 U v z 0 0
    ∀ᶠ n : ℕ in atTop, ∀ F : Set ((Fin (2*r) → Col I J) → ℤ),
      (∀ u c, ∀ x ∈ equationSpace ℂ F, tensorAction (2*r) (markMatrix row col e 1 u c) x ∈ equationSpace ℂ F) →
      Metric.infDist (pureCoordinates (2*r) w) (equationSpace ℂ F : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      2 ≤ finrank ℚ (equationSpace ℚ F) := by
  intro w
  let i : I := Classical.arbitrary I
  let u := fun (a : ℂ) (j : I) => ((a - (v j).1) / U.det,(0:ℂ))
  let S := fun a => tensorAction (2*r) (markMatrix row col e 1 (u a) 0)
  let h := pureCoordinates (2*r) w
  have hs (a : ℂ) : S a h (fun _ => .scalar) = U.det ^ (2*r) := by
    unfold S h w
    rw [tensorAction_pure,markMatrix_apply row col e 1 U v z one_ne_zero]
    simp [pureCoordinates,markNormalized]
  have hl (a : ℂ) : S a h (fun _ => .log i 0) = (-a) ^ (2*r) := by
    unfold S h w
    rw [tensorAction_pure,markMatrix_apply row col e 1 U v z one_ne_zero]
    have he : (v i).1 + U.det * ((a - (v i).1) / U.det) = a := by field_simp; ring
    simp only [pureCoordinates,markNormalized,markShift,u,if_true,one_mul,he,div_one]
    simp
  have li : LinearIndependent ℂ ![S 0 h,S 1 h] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_two] at ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    have he := congrFun ha (fun _ => Col.log i 0)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hl,Pi.zero_apply,neg_zero,
      zero_pow (show 2*r ≠ 0 by omega),mul_zero,zero_add] at he
    have h1 : a 1 = 0 := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (by norm_num))
    have he' := congrFun ha (fun _ => Col.scalar)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hs,Pi.zero_apply,h1,zero_mul,add_zero] at he'
    have h0 := (mul_eq_zero.mp he').resolve_right (pow_ne_zero _ hU)
    intro j
    fin_cases j <;> assumption
  filter_upwards [Q484.General.eventually_two_images (S 0) (S 1) li] with n hn
  intro F stable hd
  rw [← equation_rank_transfer]
  exact hn _ (stable (u 0) 0) (stable (u 1) 0) hd
#print axioms markedTwoImagesScaled


open Q484.Main Q484.HeightGrid Q484.Criterion
theorem markedStageTwoScaled (r : ℕ) (hr : 0 < r) (row col : J → I) (e : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ) (hU : U.det ≠ 0) :
    let w := markNormalized row col e 1 U v z 0 0
    ∀ᶠ n : ℕ in atTop, ∀ (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ),
      (∀ i < j, H i ≤ ((2^(n^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*n^5))⁻¹) →
      let W := markedStage r w H ε j
      (∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col e 1 u c) x ∈ W) →
      2 ≤ finrank ℚ (equationSpace ℚ (stageForms (symmetryForms (Col I J) (2*r))
        (pureCoordinates (2*r) w) H ε j)) := by
  intro w
  filter_upwards [markedTwoImagesScaled r hr row col e U v z hU,
    stage_small (Fintype.card (Fin (2*r) → Col I J))] with n hi hn
  intro H ε j prev W stable
  apply hi _ stable
  obtain ⟨x,hx,err⟩ := pure_stage_distance (2*r) w H ε j
    (2^(n^4)) (((2:ℝ)^(2*n^5))⁻¹) (one_le_pow₀ (by decide))
    (fun i h => (prev i h).1) (by positivity) (fun i h => (prev i h).2)
  refine (Metric.infDist_le_dist_of_mem (show x ∈ (W : Set _) from hx)).trans ?_
  rw [dist_eq_norm]
  exact err.trans (hn _ _ le_rfl (by positivity) le_rfl)
#print axioms markedStageTwoScaled
end Q484.Height
