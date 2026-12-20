import Q484.HeightFull.RankArchValueSection
import Q484.HeightFull.RankArchGroundAvoid
import Q484.HeightFull.ActionMilneSection
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T] {A : AbelianVariety K}
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ) (q : C)
    (π : T ⟶ A.variety) [IsMonHom π]
    (κ : ((mapFieldPoints (L:=ℂ) π)).ker ≃+ Additive ℂˣ)
    (s : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)) → schemePoints T (Over.mk (fieldSpecMap K ℂ))) (hs : ∀ a : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)), (mapFieldPoints (L:=ℂ) π) (s a) = a)
    (φ : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)) →+ C)
    (hμ : ∀ a b : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)), κ ⟨s a + s b - s (a+b), by
      change (mapFieldPoints (L:=ℂ) π) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)


open Q484.AddSection Q484.AddChange Q484.Local Q484.Projection.ProjectiveChart
local notation "O" => Over.mk (𝟙 (Spec (.of K)))
local notation "X" => Over.mk (fieldSpecMap K ℂ)
local notation "Y" => Over.mk (fieldSpecMap K L)
variable [GrpObj (Q484.Mixed.schemeTorus K Unit)] {e : A.variety.left ⟶ space (Fin 3) K}

include hμ in
theorem rankArchMilneFormula {a : A.pointsOver ℂ} (m : ActionMilneModel π e a)
    (U : A.variety.left.Opens) (sec : vectorOpen A U ⟶ T)
    (selected : U = m.Uₐ ∧ HEq sec (actionMilneSection m))
    (chart : ∀ b : A.pointsOver ℂ, b ≠ 0 → b ≠ a → b ≠ -a →
      ∃ v : X ⟶ vectorOpen A m.Uₐ, v ≫ vectorOpenMap A m.Uₐ = b.toMul ∧
        v ≫ actionMilneSection m = (s b).toMul)
    (S : ℂ → ℂ) (log : C → ℂ) (u : Y ⟶ vectorOpen A U) (z : ℂ) :
    let b := restrictPoints A.variety (fieldTowerArrow K L ℂ) (Additive.ofMul (u ≫ vectorOpenMap A U))
    b ≠ 0 → b ≠ a → b ≠ -a →
    D.rankArchValue S log q (rankArchValueEmbed D q π κ s hs φ hμ (Additive.ofMul (u ≫ sec))) z =
      sigmaInverse S z (log q) := by
  obtain ⟨eq,hsec⟩ := selected
  subst U
  have es := eq_of_heq hsec
  subst sec
  letI := actionVectorOpenMono A m.Uₐ
  exact rankArchValueSection D q π κ s hs φ hμ (vectorOpenMap A m.Uₐ) (actionMilneSection m)
    a chart S log u z

#print axioms rankArchMilneFormula
end Q484.Height
