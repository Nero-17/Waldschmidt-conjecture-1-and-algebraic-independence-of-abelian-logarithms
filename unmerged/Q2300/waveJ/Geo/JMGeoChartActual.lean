import JLGeoChartOrbit

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

-- Q484_Heights_Frobenius.tex:922 (normalized projective representatives).
-- GCE02 snapshot/Q484/Main/ProjectiveCoordinates.lean:19–54.
theorem corpet_normalized_of_integral_chart
    {I K L : Type} [Field K] [NormedField L]
    (y : Spec (.of L) ⟶ space I K) (j : I) (hj : inChart y j)
    (b : ∀ k, ‖affineCoord y j hj k‖ ≤ 1) :
    Normalized y (affineCoord y j hj) :=
  ⟨b, ⟨j, affineCoord_self y j hj⟩, affineCoord_ne y j hj,
    fun r hr k => affineCoord_mul y j r hj hr k⟩

theorem corpet_integral_tendsto_change_iff
    {L : Type} [NontriviallyNormedField L]
    {K : Type} [Field K] [Algebra K L]
    {A : AbelianVariety K} {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) (P : ℕ → A.pointsOver L)
    (i j : I) (r : ℕ → I)
    (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j)
    (hr : ∀ n, inChart ((P n).toMul.left ≫ f) (r n))
    (bj : ∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1)
    (br : ∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) (r n) (hr n) k‖ ≤ 1) :
    Tendsto (fun n => ‖affineCoord ((P n).toMul.left ≫ f) (r n) (hr n) i‖)
      atTop (𝓝 0) ↔
    Tendsto (fun n => ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) i‖)
      atTop (𝓝 0) := by
  have h (n : ℕ) := corpet_normalized_of_integral_chart
    ((P n).toMul.left ≫ f) j (hj n) (bj n)
  exact corpet_affineCoord_tendsto_change_iff f P
    (fun n => affineCoord ((P n).toMul.left ≫ f) j (hj n))
    (fun n => (h n).unit) bj (fun n => (h n).chart) i j r hj hr bj br

#print axioms corpet_integral_tendsto_change_iff
end Q484.Main
