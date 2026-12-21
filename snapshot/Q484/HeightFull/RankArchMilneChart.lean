import Q484.HeightFull.RankArchValueSection
import Q484.HeightFull.RankArchGroundAvoid
import Q484.HeightFull.ActionMilneSection
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T] {A : AbelianVariety K}
    (π : T ⟶ A.variety) [IsMonHom π]
open Q484.AddSection Q484.AddChange Q484.Local Q484.Projection.ProjectiveChart
local notation "X" => Over.mk (fieldSpecMap K ℂ)
local notation "Y" => Over.mk (fieldSpecMap K L)
variable [GrpObj (Q484.Mixed.schemeTorus K Unit)] {e : A.variety.left ⟶ space (Fin 3) K}


theorem rankArchMilneChart {a : A.pointsOver ℂ} (m : ActionMilneModel π e a)
    (U : A.variety.left.Opens) (sec : vectorOpen A U ⟶ T)
    (selected : U = m.Uₐ ∧ HEq sec (actionMilneSection m))
    (s : A.pointsOver ℂ → schemePoints T X)
    (chart : ∀ b : A.pointsOver ℂ, b ≠ 0 → b ≠ a → b ≠ -a →
      ∃ v : X ⟶ vectorOpen A U, v ≫ vectorOpenMap A U = b.toMul ∧ v ≫ sec = (s b).toMul) :
    ∀ b : A.pointsOver ℂ, b ≠ 0 → b ≠ a → b ≠ -a →
      ∃ v : X ⟶ vectorOpen A m.Uₐ, v ≫ vectorOpenMap A m.Uₐ = b.toMul ∧
        v ≫ actionMilneSection m = (s b).toMul := by
  obtain ⟨eq,hsec⟩ := selected
  subst U
  have es := eq_of_heq hsec
  subst sec
  exact chart

#print axioms rankArchMilneChart
end Q484.Height
