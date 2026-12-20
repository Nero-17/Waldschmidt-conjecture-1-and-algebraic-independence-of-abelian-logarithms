import Q484.HeightFull.MarkedUnitChartKernel
import Q484.AddChange.BaseChange

namespace Q484.HeightFull
open CategoryTheory Q484.Height.IntegralTorus

theorem rankArchTorusAxisChange (K L F : Type) [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F] (t : Additive Lˣ) :
    Q484.AddChange.changeArrow (IsScalarTower.toAlgHom K L F) ≫
      unitPoint K L Unit (fun _ => t) =
    unitPoint K F Unit (fun _ =>
      Additive.ofMul (Units.map (algebraMap L F).toMonoidHom t.toMul)) := by
  exact markedUnitTower K L F Unit (fun _ => t)

#print axioms rankArchTorusAxisChange
end Q484.HeightFull
