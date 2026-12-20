import Q484.JointCrystal.ManyNodeOrdered
import Q484.JointCrystal.ManyPairPoints
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
open WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 2000000
theorem manyPairCommonRef {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [IsGalois K M] [DecidableEq M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t)) :
    ∃ ρref : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N,
      (∀ g : Ω ≃ₐ[K] Ω, ρref (g.restrictNormal M) =
        manyNodeLetterAct (fun _ : Option ι => betti none) N (NeZero.ne N) g) ∧
      ∀ (g : Ω ≃ₐ[K] Ω) x i t,
        manyNodeDecode (fun _ : Option ι => betti none) N (ρref (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode (fun _ : Option ι => betti none) N x i t) := by
  obtain ⟨ρref,hρref⟩ := manyNodeLetter_descend (fun _ : Option ι => betti none) N M
    (fun g hg _ => manyPairFixed betti N M ρ decode g hg none)
  refine ⟨ρref,hρref,?_⟩
  intro g x i t
  rw [hρref,manyNodeDecode_act]
#print axioms manyPairCommonRef
end Q484.JointCrystal
