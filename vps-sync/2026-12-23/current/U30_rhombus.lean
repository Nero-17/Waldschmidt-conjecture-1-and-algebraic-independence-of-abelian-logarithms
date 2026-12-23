import U30_cuts
import Q484.Perimeter.Rhombus

namespace Q484.Perimeter.Scalar
open Q484.Tensor Q484.Spectral Filter
open scoped Topology

/-- The vertical radius is fixed before sending the horizontal radius to infinity. -/
theorem u30_excess_limit (C : ℝ) :
    Tendsto (fun R : ℝ => 2 * Real.sqrt (R^2+C^2) - 2*R) atTop (𝓝 0) := by
  have up : Tendsto (fun R : ℝ => 2*C^2/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := Real.sqrt_le_sqrt (show R^2 ≤ R^2+C^2 by nlinarith)
    rw [Real.sqrt_sq hR.le] at h
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    apply (le_div_iff₀ hR).mpr
    nlinarith [sq_nonneg C, Real.sq_sqrt (show 0 ≤ R^2+C^2 by positivity),
      sq_nonneg (Real.sqrt (R^2+C^2) - R)]

variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)

include diag pos pair

theorem u30_diameter {t : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (ht : t.Finite)
    (ha : a ∈ t) (hb : b ∈ t) : cartesianLength a b ≤ Δ t := by
  rw [← pair]
  apply price_mono G diag pos ht (Set.insert_nonempty _ _)
  exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)

theorem u30_horizontal (R C : ℝ) (hr : 0 < R) :
    2 * R ≤ Δ {(0,C),(0,-C),(R,0),(-R,0)} := by
  have h := u30_diameter G diag pos pair
    (t := {(0,C),(0,-C),(R,0),(-R,0)}) (a := (R,0)) (b := (-R,0))
    (by simp) (by simp) (by simp)
  simpa only [cartesianLength, sub_neg_eq_add, sub_self,
    show (0 : ℝ)^2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs,
    abs_of_pos (add_pos hr hr), two_mul] using h

/-- The same price and configuration enter both the cut comparison and
the diameter lower bound in the enclosing rhombus. -/
theorem u30_rhombus {s : Set (ℝ × ℝ)} (hs : s.Finite) (ns : s.Nonempty) :
    δ s - Δ s = 0 := by
  refine le_antisymm ?_ (u30_cuts G diag pos pair hs ns hs ns (Set.Subset.refl _)).1
  refine rhombus_bound Δ ?_ ?_ hs ns
  · intro a b ha na hb nb hab
    exact (u30_cuts G diag pos pair ha na hb nb
      (convexHull_min hab (convex_convexHull ℝ b))).2
  · intro t a b ht ha hb
    exact u30_diameter G diag pos pair ht ha hb

#print axioms u30_excess_limit
#print axioms u30_horizontal
#print axioms u30_rhombus
end Q484.Perimeter.Scalar
