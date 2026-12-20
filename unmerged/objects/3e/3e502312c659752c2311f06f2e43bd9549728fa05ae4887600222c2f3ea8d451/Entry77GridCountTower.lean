import Q484.Katz.Entry77GridBasis
import Q484.JointCrystal.ManyPairCommonAxes
namespace Q484.Katz
open Q484.Height Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.Crystal Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction

theorem entry77GridCountTower {ι : Type} [Fintype ι] [DecidableEq ι]
    {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois L Ω]
    {W : Option ι → WeierstrassCurve.Affine L} (betti : ∀ i, CurveBetti (W i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField L Ω) [Normal L M] [DecidableEq M]
    (ρ : (M ≃ₐ[L] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[L] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t)) (i : Option ι) :
    Nat.card (killedBy N ((W i).baseChange M).Point) = N^2 := by
  obtain ⟨_,β,_⟩ := manyPairCommonAxes betti N M ρ decode (fun j => j)
  exact complexTorsion_card_of_basis N (β i) (NeZero.ne N)

#print axioms entry77GridCountTower
end Q484.Katz
