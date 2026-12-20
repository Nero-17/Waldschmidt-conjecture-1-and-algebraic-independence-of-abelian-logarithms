import Q484.HeightFull.RankArchGeneratedTorsion
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 2000000
#check IntermediateField.countable_adjoin
#check IntermediateField.adjoin_countable
#check IntermediateField.countable_adjoin_of_countable
#check IntermediateField.adjoin.fg
#check Algebra.EssFiniteType.countable
#check Subfield.countable_closure
#check WeierstrassCurve.Affine.Point.map
#check WeierstrassCurve.Affine.Point.map_injective
#check WeierstrassCurve.Affine.map_nonsingular
#check WeierstrassCurve.map_Δ
#check WeierstrassCurve.isUnit_Δ
end Q484.HeightFull
