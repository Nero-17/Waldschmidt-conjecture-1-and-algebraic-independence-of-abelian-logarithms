import Q484.Readout.SchemeGrid
import Q484.HeightFull.RankStopRoot
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.HeightFull Q484.Height.IntegralTorus CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ] [IsAlgClosed L]
theorem rankStopSectionLayerInj {S : Over (Spec (.of K))} [GrpObj S] [IsCommMonObj S]
    (incl : schemeTorus K Unit ⟶ S)
    (incMap : Additive Lˣ →+ fieldRows S L)
    (hinc : ∀ a, (incMap a).toMul = unitPoint K L Unit (fun _ => a) ≫ incl)
    {C : Type} (embed : fieldRows S L → C) (value : C → ℂ → ℂ)
    (axis : ∀ a : Additive Lˣ, value (embed (Additive.ofMul (unitPoint K L Unit
      (fun _ => a) ≫ incl))) 0 = algebraMap L ℂ (a.toMul : L)) : Function.Injective incMap := by
  apply rankStopRootInj incMap (fun z => value (embed z) 0)
  intro a
  have ha := congrArg Additive.ofMul (hinc a)
  exact (congrArg (fun y => value (embed y) 0) ha).trans (axis a)
#print axioms rankStopSectionLayerInj
end Q484.Height
