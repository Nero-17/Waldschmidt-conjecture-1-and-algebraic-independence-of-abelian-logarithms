import Q484.JointCrystal.ManyNodeDecode
import Q484.Crystal.AffineChart
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t))

include decode in
theorem manyPairFixed (g : Ω ≃ₐ[K] Ω) (hg : g.restrictNormal M = 1)
    (i : Option ι) (x : killedBy N ((E i).baseChange Ω).Point) :
    g • x.val = x.val := by
  let y : ManyNodePoints E Ω N := Function.update (fun _ _ => 0) i (fun _ => x)
  have hy : y i 0 = x := by simp [y]
  have he := decode g ((manyNodeDecode betti N).symm y) i 0
  rw [hg,map_one] at he
  change manyNodeDecode betti N ((manyNodeDecode betti N).symm y) i 0 = _ at he
  rw [Equiv.apply_symm_apply,hy] at he
  exact congrArg Subtype.val he.symm

include decode in
theorem manyPairCoords (i : Option ι) (x : killedBy N ((E i).baseChange Ω).Point) (b : Bool) :
    affineCoords _ x.val b ∈ M := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
  intro g hg
  have hr : g.restrictNormal M = 1 := by
    apply AlgEquiv.ext
    intro a
    apply (algebraMap M Ω).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg a a.property
  have he := manyPairFixed betti N M ρ decode g hr i x
  have hmap (P : ((E i).baseChange Ω).Point) :
      g (affineCoords _ P b) = affineCoords _ (g • P) b := by
    cases P with
    | zero => exact map_zero g
    | some a c h => cases b <;> rfl
  exact (hmap x.val).trans (congrArg (fun P => affineCoords _ P b) he)

#print axioms manyPairFixed
#print axioms manyPairCoords
end Q484.JointCrystal

