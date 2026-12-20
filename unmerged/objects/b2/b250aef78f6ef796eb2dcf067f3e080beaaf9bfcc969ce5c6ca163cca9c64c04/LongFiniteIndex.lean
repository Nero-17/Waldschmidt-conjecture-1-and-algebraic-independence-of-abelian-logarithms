import Q484.Height.BernardiSmoothProduct
import Q484.Height.BernardiSumProduct
import Q484.HeightDisk.LongGroupEquiv
namespace Q484.Height
open WeierstrassCurve.Affine Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 1800000
theorem longDiagonal (W : WeierstrassCurve.Affine K) [W.IsElliptic] (x : K) :
    0 < ‖bernardiSumNum W x x‖ + ‖bernardiProdNum W x x‖ := by
  by_cases h : bernardiSumNum W x x = 0
  · let y := -(W.a₁*x+W.a₃)/2
    have e := bernardiSumNum_diag W x y
    rw [show 2*y+W.a₁*x+W.a₃ = 0 by unfold y; ring,h] at e
    have eq : W.Equation x y := by
      rw [equation_iff]
      linear_combination -e / 4
    have ne := (bernardiSmoothProduct_diag W (equation_iff_nonsingular.mp eq)).resolve_left (not_not.mpr h)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr ne)
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _)

theorem longCoordGap (W : WeierstrassCurve.Affine K) (H : AddSubgroup W.Point)
    (R : ℝ) (hr : 0 ≤ R)
    (bound : ∀ (x y : K) (h : W.Nonsingular x y), Point.some x y h ∉ H → ‖x‖ ≤ R)
    {x y u v : K} (a : W.Nonsingular x y) (b : W.Nonsingular u v)
    (ha : Point.some x y a + Point.some u v b ∉ H)
    (hs : Point.some x y a - Point.some u v b ∉ H) :
    ‖bernardiSumNum W x u‖ + ‖bernardiProdNum W x u‖ ≤ (R+R+R*R)*‖x-u‖^2 := by
  have ne : x ≠ u := by
    intro e
    rcases (Point.X_eq_iff (h₁ := a) (h₂ := b)).mp e with eq|eq
    · exact hs (by rw [eq,sub_self]; exact H.zero_mem)
    · exact ha (by rw [eq,neg_add_cancel]; exact H.zero_mem)
  have nn : ¬(x=u ∧ y=W.negY u v) := fun h => ne h.1
  have nm : ¬(x=u ∧ y=W.negY u (W.negY u v)) := fun h => ne h.1
  rw [Point.add_some nn] at ha
  rw [sub_eq_add_neg,Point.neg_some,Point.add_some nm] at hs
  have hp := bound _ _ _ ha
  have hm := bound _ _ _ hs
  have h1 := (norm_add_le _ _).trans (add_le_add hp hm)
  have h2 := mul_le_mul hp hm (norm_nonneg _) hr
  rw [← norm_mul] at h2
  rw [bernardi_addX_sum W a.1 b.1 ne] at h1
  rw [bernardi_addX_product W a.1 b.1 ne] at h2
  rw [norm_div,norm_pow] at h1 h2
  have pos := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2
  rw [add_mul (R+R)]
  exact add_le_add ((div_le_iff₀ pos).mp h1) ((div_le_iff₀ pos).mp h2)
#print axioms longCoordGap
#check QuotientAddGroup.mk'_surjective
#check QuotientAddGroup.eq_zero_iff
#check IsCompact.tendsto_subseq
#check AddSubgroup.index_nsmul_mem
#check Module.Finite.properSpace
end Q484.Height
