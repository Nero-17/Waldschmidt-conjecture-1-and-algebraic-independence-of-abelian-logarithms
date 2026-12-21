import Q484.JointCrystal.PairRealTowerCompat23

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 1800000

theorem pairRealTowerContain23 {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t,
      manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
        torsionTranslate N g (manyNodeDecode betti N x i t)) :
    IntermediateField.fixedField (manyNodeLetterAct betti N (NeZero.ne N)).ker ≤ M := by
  intro z hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
  intro g hg
  have hr : g.restrictNormal M = 1 := by
    apply AlgEquiv.ext
    intro a
    apply (algebraMap M Ω).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg a a.property
  apply (IntermediateField.mem_fixedField_iff _ z).mp hz g
  apply MonoidHom.mem_ker.mpr
  exact manyNodeLetterAct_fixed betti N g (manyPairFixed betti N M ρ decode g hr)

#print axioms pairRealTowerContain23
end Q484.JointCrystal
