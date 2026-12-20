import Q484.HeightFull.GridTargetPoint
import Q484.HeightFull.GridModelMatch
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [CharZero K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)

include h1 h2 h3 h4 h6
theorem gridTargetThreshold (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (Q : Point (C₀.baseChange K)) :
    let P := jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q)
    (p:ℝ)^12 ≤ ‖g (gridAffineX C₀ Q)‖ ↔
      (p:ℝ)^12 ≤ ‖affineCoords (M.map g).toAffine P false‖ := by
  intro P
  by_cases hn : Q = 0
  · subst Q
    unfold P
    rw [map_zero,map_zero]
    change (p:ℝ)^12 ≤ ‖g 0‖ ↔ (p:ℝ)^12 ≤ ‖(0:L)‖
    rw [map_zero]
  have eq := (gridModelMatch C₀ M g h1 h2 h3 h4 h6 Q hn 0 P (by rw [sub_zero])).1
  rw [map_zero,zero_add] at eq
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hb : ‖(M.map g).b₂/12‖ < (p:ℝ)^12 := by
    refine lt_of_le_of_lt (norm_b₂_div_twelve p _ ?_) (pow_lt_pow_right₀ hp1 (by decide))
    have four : ‖(4:L)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one L 4
    rw [WeierstrassCurve.b₂]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a1
    · rw [norm_mul]; exact mul_le_one₀ four (norm_nonneg _) a2
  rw [eq]
  constructor
  · intro h
    exact (le_max_iff.mp (h.trans (IsUltrametricDist.norm_add_le_max _ _))).resolve_right hb.not_ge
  · intro h
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hb.trans_le h).ne']
    exact h.trans (le_max_left _ _)

theorem gridTargetModel (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1) (a3 : ‖g M.a₃‖ ≤ 1)
    (a4 : ‖g M.a₄‖ ≤ 1) (a6 : ‖g M.a₆‖ ≤ 1)
    (Q : Point (C₀.baseChange K)) (hx : (p:ℝ)^12 ≤ ‖g (gridAffineX C₀ Q)‖) :
    let E := M.map g
    let P := jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q)
    let U := affineCoords E.toAffine P false
    let v := affineCoords E.toAffine P true
    (v^2 + E.a₁*U*v + E.a₃*v = U^3 + E.a₂*U^2 + E.a₄*U + E.a₆) ∧
      v ≠ 0 ∧ ‖-1/v‖ < 1 ∧ ‖-U/v‖ ≤ ((p:ℝ)^6)⁻¹ :=
  gridTargetPoint (M.map g) p a1 a2 a3 a4 a6 _
    ((gridTargetThreshold C₀ M g h1 h2 h3 h4 h6 p a1 a2 Q).mp hx)
#print axioms gridTargetThreshold
#print axioms gridTargetModel
end Q484.Height
