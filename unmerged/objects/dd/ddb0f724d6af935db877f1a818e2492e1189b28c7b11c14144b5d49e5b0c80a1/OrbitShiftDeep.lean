import Q484.HeightFull.OrbitShiftFormal
import Q484.HeightFull.OrbitShiftAll
namespace Q484.Height
open Q484.Crystal WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 3000000
variable {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (N : ℕ) [NeZero N]

include h₁ h₂ h₃ ha hb in
theorem deep_iff (P : W.Point) (hp : P ≠ 0) :
    1 / ‖(N : K)‖^2 < ‖affineCoords W P false‖ ↔
      1 < ‖affineCoords W P false‖ ∧
      ‖affineCoords W P false / affineCoords W P true‖ < ‖(N : K)‖ := by
  have hn : 0 < ‖(N : K)‖ := norm_pos_iff.mpr (by exact_mod_cast NeZero.ne N)
  have hu := IsUltrametricDist.norm_natCast_le_one K N
  have le : 1 ≤ 1 / ‖(N : K)‖^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_one₀ hn.le hu
  by_cases h : 1 < ‖affineCoords W P false‖
  · obtain ⟨_,_,_,eq,_,_⟩ := trace_slope_ball_coords W.a₄ W.a₆ _ _ ha hb
      (trace_slope_ball_short W h₁ h₂ h₃ P hp) h
    rw [and_iff_right h,div_lt_iff₀ (by positivity)]
    have pos := zero_lt_one.trans h
    constructor
    · intro H
      apply lt_of_pow_lt_pow_left₀ 2 hn.le
      exact (mul_lt_mul_iff_right₀ pos).mp (eq.trans_lt H)
    · intro H
      exact eq.symm.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ H (norm_nonneg _) (by decide)) pos)
  · exact iff_of_false (fun h' => h (le.trans_lt h')) (fun h' => h h'.1)

include h₁ h₂ h₃ ha hb in
theorem deep_add (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (he : P ≠ -Q)
    (left : 1 / ‖(N : K)‖^2 < ‖affineCoords W P false‖)
    (right : 1 / ‖(N : K)‖^2 < ‖affineCoords W Q false‖) :
    1 / ‖(N : K)‖^2 < ‖affineCoords W (P+Q) false‖ := by
  obtain ⟨big,hP⟩ := (deep_iff W h₁ h₂ h₃ ha hb N P hp).mp left
  obtain ⟨big',hQ⟩ := (deep_iff W h₁ h₂ h₃ ha hb N Q hq).mp right
  have hn : P+Q ≠ 0 := fun e => he (eq_neg_of_add_eq_zero_left e)
  have hs := receiving_ball_add W h₁ h₂ h₃ ha hb P Q hp hq he big big'
  refine (deep_iff W h₁ h₂ h₃ ha hb N _ hn).mpr ⟨hs,?_⟩
  let x := fun R => affineCoords W R false
  let y := fun R => affineCoords W R true
  have eqn := trace_slope_ball_short W h₁ h₂ h₃
  obtain ⟨hy,hr,hr1,_,hw,px⟩ :=
    trace_slope_ball_coords W.a₄ W.a₆ (x P) (y P) ha hb (eqn P hp) big
  obtain ⟨hv,_,hr2,_,hw',pu⟩ :=
    trace_slope_ball_coords W.a₄ W.a₆ (x Q) (y Q) ha hb (eqn Q hq) big'
  let r := max ‖x P/y P‖ ‖x Q/y Q‖
  have pos : 0 < r := hr.trans_le (le_max_left _ _)
  have small : r < 1 := max_lt hr1 hr2
  have same : x P = x Q → y P = y Q := by
    intro h
    rcases (trace_slope_coordinate_iff W P Q hp hq).mp h with e | e
    · rw [e]
    · exact (he (by rw [e,neg_neg])).elim
  obtain ⟨ne,bound,_⟩ := trace_slope_ball_step W h₁ h₂ h₃ ha hb
    (x P) (y P) (x Q) (y Q) r pos small hy hv same (le_max_left _ _) (le_max_right _ _)
    (hw.le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 3))
    (hw'.le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 3))
    (eqn P hp) (eqn Q hq) px pu
  have sy := (trace_slope_ball_sum W P Q hp hq he).2

  have hh := (trace_slope_ball_coords W.a₄ W.a₆ _ _ ha hb (eqn _ hn) hs).2.2.2.2.1
  apply lt_of_pow_lt_pow_left₀ 3 (norm_nonneg _)
  rw [← hh,sy]
  exact bound.trans_lt (pow_lt_pow_left₀ (max_lt hP hQ) pos.le (by decide))

def deepFormalSubgroup : AddSubgroup W.Point where
  carrier := {P | P = 0 ∨ 1 / ‖(N : K)‖^2 < ‖affineCoords W P false‖}
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro P (rfl | h)
    · exact Or.inl neg_zero
    · right
      cases P <;> exact h
  add_mem' := by
    intro P Q h k
    by_cases hp : P = 0
    · rwa [hp,zero_add]
    by_cases hq : Q = 0
    · rwa [hq,add_zero]
    by_cases he : P = -Q
    · exact Or.inl (by rw [he,neg_add_cancel])
    exact Or.inr (deep_add W h₁ h₂ h₃ ha hb N P Q hp hq he
      (Or.resolve_left h hp) (Or.resolve_left k hq))

theorem deepFormal_no_torsion :
    ∀ z ∈ deepFormalSubgroup W h₁ h₂ h₃ ha hb N, N • z = 0 → z = 0 := by
  intro z hz ht
  by_contra hn
  exact (Or.resolve_left hz hn).not_ge (trace_slope_ball_point W h₁ h₂ h₃ ha hb z hn N ht
    (by exact_mod_cast NeZero.ne N) (IsUltrametricDist.norm_natCast_le_one K N))

theorem deepFormal_log (P : W.Point) (h : P ∉ deepFormalSubgroup W h₁ h₂ h₃ ha hb N) :
    P ≠ 0 ∧ Real.log (max 1 ‖affineCoords W P false‖) ≤ 2 * Real.log ‖(N : K)‖⁻¹ := by
  have hn : 0 < ‖(N : K)‖ := norm_pos_iff.mpr (by exact_mod_cast NeZero.ne N)
  have hu := IsUltrametricDist.norm_natCast_le_one K N
  refine ⟨fun e => h (Or.inl e),?_⟩
  have hl : max 1 ‖affineCoords W P false‖ ≤ 1 / ‖(N : K)‖^2 := by
    refine max_le ?_ (le_of_not_gt (fun e => h (Or.inr e)))
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_one₀ hn.le hu
  have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hl
  rw [one_div,← inv_pow,Real.log_pow] at hh
  simpa using hh

end
end Q484.Height
