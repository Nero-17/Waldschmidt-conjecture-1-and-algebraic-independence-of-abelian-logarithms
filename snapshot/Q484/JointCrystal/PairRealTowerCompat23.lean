import Q484.JointCrystal.ManyPairFixed

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 1400000

theorem pairRealTowerCompat23 {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (act : ∀ (g : Ω ≃ₐ[K] Ω) x i t,
      (manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t).val =
        g • (manyNodeDecode betti N x i t).val)
    (g : Ω ≃ₐ[K] Ω) :
    ρ (g.restrictNormal M) = manyNodeLetterAct betti N (NeZero.ne N) g := by
  apply LinearEquiv.ext
  intro x
  apply (manyNodeDecode betti N).injective
  funext i t
  rw [manyNodeDecode_act]
  exact Subtype.ext (act g x i t)

#print axioms pairRealTowerCompat23
end Q484.JointCrystal
