import Q484.HeightFull.DescendGroupStage
import Q484.HeightFull.DescendGroupInjective
import Q484.HeightFull.DescendAssocLaw
import Q484.HeightFull.DescendUnitLaw
import Q484.HeightFull.DescendInverseLaw
import Q484.HeightFull.DescendCommLaw
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem descendGroupFromFiber {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing j)))) [Flat X.hom] [IsSeparated X.hom]
    {Y : Over (Spec (.of K))} [GrpObj Y] [IsCommMonObj Y]
    (t : Y ≅ (Over.pullback (descendTailBase j)).obj X)
    (m : X ⊗ X ⟶ X) (i : X ⟶ X) (e : 𝟙_ (Over (Spec (.of (actionRankRing j)))) ⟶ X) :
    let F := Over.pullback (descendTailBase j)
    (t.hom ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map m = μ[Y] ≫ t.hom →
    t.hom ≫ F.map i = ι[Y] ≫ t.hom →
    Functor.LaxMonoidal.ε F ≫ F.map e = η[Y] ≫ t.hom →
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom t.hom ∧ μ[X] = m ∧ ι[X] = i ∧ η[X] = e := by
  intro F hm hi he
  obtain ⟨one,left,right,two,three⟩ := descendGroupInjective j X
  obtain ⟨hl,hr⟩ := descendUnitLaw F t m e hm he left right
  obtain ⟨hli,hri⟩ := descendInverseLaw F t one m i e hm hi he
  exact descendGroupStage (descendTailBase j) t m i e hl hr
    (descendAssocLaw F t three m hm) hli hri (descendCommLaw F t two m hm) hm he

#print axioms descendGroupFromFiber
end Q484.HeightFull
