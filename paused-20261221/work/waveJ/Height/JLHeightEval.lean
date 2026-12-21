import JLHeightRing
import JKHeightSegre

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
open MvPolynomial Q484.Height.SegreChart
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem segreChart_eval {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b) :
    (MvPolynomial.aeval (R := K) (Sum.elim
      (fun i : {i : Fin n // i ≠ a} => pivotRatios e a z ha i.val)
      (fun j : {j : Fin n // j ≠ b} => pivotRatios e b (-z) hb j.val))).comp
        (chartMap K a b) =
    MvPolynomial.aeval (fun p : {p : Fin n × Fin n // p ≠ (a,b)} =>
      pivotRatios e a z ha p.val.1 * pivotRatios e b (-z) hb p.val.2) := by
  ext p
  by_cases hi : p.val.1 = a <;> by_cases hj : p.val.2 = b <;>
    simp [chartMap, hi, hj, pivotRatios_diag]

end Q484.AddChange
