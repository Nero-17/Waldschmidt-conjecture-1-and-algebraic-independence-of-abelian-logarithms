import JKGeoChartRatio
import JKGeoSequence

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The limit in the sequential separation criterion is unchanged if
each term is evaluated in a separately chosen integral chart. -/
theorem corpet_affineCoord_tendsto_change_iff
    {L : Type} [NontriviallyNormedField L]
    {K : Type} [Field K] [Algebra K L]
    {A : AbelianVariety K} {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) (P : ℕ → A.pointsOver L)
    (x : ℕ → I → L) (unit : ∀ n, ∃ k, x n k = 1)
    (bound : ∀ n k, ‖x n k‖ ≤ 1)
    (chart : ∀ n (j : I) (hj : inChart ((P n).toMul.left ≫ f) j) (k : I),
      x n k = x n j * affineCoord ((P n).toMul.left ≫ f) j hj k)
    (i j : I) (r : ℕ → I)
    (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j)
    (hr : ∀ n, inChart ((P n).toMul.left ≫ f) (r n))
    (bj : ∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1)
    (br : ∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) (r n) (hr n) k‖ ≤ 1) :
    Tendsto (fun n => ‖affineCoord ((P n).toMul.left ≫ f) (r n) (hr n) i‖)
      atTop (𝓝 0) ↔
    Tendsto (fun n => ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) i‖)
      atTop (𝓝 0) := by
  have eq : (fun n => ‖affineCoord ((P n).toMul.left ≫ f) (r n) (hr n) i‖) =
      (fun n => ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) i‖) := by
    funext n
    exact corpet_affineCoord_norm_change f (P n) (x n) (unit n) (bound n)
      (chart n) (r n) j (hr n) (hj n) (br n) (bj n) i
  rw [eq]

#print axioms corpet_affineCoord_tendsto_change_iff
end Q484.Main
