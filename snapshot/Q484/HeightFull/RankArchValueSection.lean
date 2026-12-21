import Q484.HeightFull.RankArchSectionZero
import Q484.HeightFull.RankArchValueEmbed
import Q484.HeightFull.RankArchSigmaValue
import Q484.HeightFull.MarkedGroundUnitGood
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedUnitChartKernel
import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {T B : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T] [GrpObj B] [IsCommMonObj B]
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ) (q : C)
    (π : T ⟶ B) [IsMonHom π]
    (κ : ((mapFieldPoints (L:=ℂ) π)).ker ≃+ Additive ℂˣ)
    (s : schemePoints B (Over.mk (fieldSpecMap K ℂ)) → schemePoints T (Over.mk (fieldSpecMap K ℂ))) (hs : ∀ a : schemePoints B (Over.mk (fieldSpecMap K ℂ)), (mapFieldPoints (L:=ℂ) π) (s a) = a)
    (φ : schemePoints B (Over.mk (fieldSpecMap K ℂ)) →+ C)
    (hμ : ∀ a b : schemePoints B (Over.mk (fieldSpecMap K ℂ)), κ ⟨s a + s b - s (a+b), by
      change (mapFieldPoints (L:=ℂ) π) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)

include hμ in
theorem rankArchValueSection {U : Over (Spec (.of K))} (op : U ⟶ B) [Mono op] (sec : U ⟶ T)
    (mark : schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (chart : ∀ b : schemePoints B (Over.mk (fieldSpecMap K ℂ)), b ≠ 0 → b ≠ mark → b ≠ -mark →
      ∃ v : (Over.mk (fieldSpecMap K ℂ)) ⟶ U, v ≫ op = b.toMul ∧ v ≫ sec = (s b).toMul)
    (S : ℂ → ℂ) (log : C → ℂ) (u : (Over.mk (fieldSpecMap K L)) ⟶ U) (z : ℂ) :
    let b : schemePoints B (Over.mk (fieldSpecMap K ℂ)) := restrictPoints B (fieldTowerArrow K L ℂ) (Additive.ofMul (u ≫ op))
    b ≠ 0 → b ≠ mark → b ≠ -mark →
    D.rankArchValue S log q (rankArchValueEmbed D q π κ s hs φ hμ (Additive.ofMul (u ≫ sec))) z =
      sigmaInverse S z (log q) := by
  intro b hn hp hm
  have hb : (Additive.ofMul ((fieldTowerArrow K L ℂ ≫ u) ≫ op) : schemePoints B (Over.mk (fieldSpecMap K ℂ))) = b :=
    congrArg Additive.ofMul (Category.assoc _ _ _)
  have he := rankArchSectionZero D q (mapFieldPoints (L:=ℂ) π) κ s hs φ hμ op sec mark chart (fieldTowerArrow K L ℂ ≫ u)
  dsimp only at he
  rw [hb] at he
  have hsec : restrictPoints T (fieldTowerArrow K L ℂ) (Additive.ofMul (u ≫ sec)) =
      Additive.ofMul ((fieldTowerArrow K L ℂ ≫ u) ≫ sec) :=
    congrArg Additive.ofMul (Category.assoc _ _ _).symm
  rw [rankArchValueEmbed,AddMonoidHom.comp_apply,hsec,he hn hp hm,D.rankArchValue_section]

theorem rankArchValueOnto : Function.Surjective (D.projection q) :=
  fun x => ⟨D.zeroSection q x,rfl⟩

#print axioms rankArchValueSection
#print axioms rankArchValueOnto
end Q484.Height
