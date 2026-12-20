import Q484.HeightFull.DescendIsoAt
import Q484.HeightFull.DescendSquare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 100000

theorem descendIsoTail {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    {X Y : Over (Spec (.of (actionRankRing i)))}
    [Flat X.hom] [IsSeparated X.hom] [Flat Y.hom] [IsSeparated Y.hom]
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left] [LocallyOfFinitePresentation X.hom]
    (f : X ⟶ Y) [IsIso ((Over.pullback (descendTailBase i)).map f)] :
    ∀ᶠ j in atTop, IsIso ((Over.pullback (descendNext i j)).map f) := by
  have ht := descendOverTail i (X := Y) (Y := X) (inv ((Over.pullback (descendTailBase i)).map f))
  refine ht.mono ?_
  intro j hj
  obtain ⟨d,hd⟩ := descendToSquare i j (X := Y) (Y := X) (inv ((Over.pullback (descendTailBase i)).map f)) hj
  exact descendIsoAt (i ⊔ j) (S := Spec (.of (actionRankRing i)))
    (b := descendTailBase i) (t := descendNext i j) (X := X) (Y := Y)
    (descendNextComm i j) f d hd

#print axioms descendIsoTail
end Q484.HeightFull


