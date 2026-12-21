import JActualHeightAxisLimit
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)

theorem actualSilvermanFromDuplication
    (closed : IsClosedImmersion e) (proj : e ≫ projection (Fin n) K = A.variety.hom)
    (D B : ℝ) (hD : 0 ≤ D)
    (dup : ∀ z u v, actualAxisValue e z u → actualAxisValue e (z + z) v →
      |v - 4 * u| ≤ D)
    (upper : ∀ x y u v r s, actualAxisValue e x u → actualAxisValue e y v →
      actualAxisValue e (x + y) r → actualAxisValue e (x - y) s →
      r + s ≤ 2 * u + 2 * v + B) :
    SilvermanGeometric A ∧ SymmetricHeight A := by
  obtain ⟨h,hd,bound⟩ := actualAxisLimit (actualAxisValue e) (actualAxisValue_exists e) D hD dup
  exact actualSilvermanOfUpper e closed proj h (D/3) B hd bound upper

end Q484.AddChange
