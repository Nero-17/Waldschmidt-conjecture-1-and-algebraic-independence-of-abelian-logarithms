import Q484.JointCrystal.ManyNodeTorsionField
import Q484.JointCrystal.ManyNodeOrdered

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Readout
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000

theorem pairRealTowerRho23 {σ : Type} [DecidableEq σ] [Fintype σ]
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    [IsGalois K L] {E : Option σ → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (N : ℕ) [NeZero N]
    (M : IntermediateField K L) [IsGalois K M]
    (hM : IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker ≤ M) :
    ∃ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter σ) N,
      ∀ g : L ≃ₐ[K] L, ρ (g.restrictNormal M) = manyNodeLetterAct d N (NeZero.ne N) g := by
  classical
  apply manyNodeLetter_descend d N M
  intro g hg i x
  let A := IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker
  have ha : g ∈ A.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    let w : M := ⟨z,hM hz⟩
    have hw := g.restrictNormal_commutes M w
    rw [hg] at hw
    exact hw.symm
  have hb := manyNodeTorsionField d N
  have he : manyNodeLetterAct d N (NeZero.ne N) g = 1 :=
    MonoidHom.mem_ker.mp (show g ∈ (manyNodeLetterAct d N (NeZero.ne N)).ker from
      hb.2.2.1 ▸ ha)
  let y : ManyNodePoints E L N := Function.update (fun _ _ => 0) i (fun _ => x)
  obtain ⟨v,hv⟩ := (manyNodeDecode d N).surjective y
  have ht := manyNodeDecode_act d N g v i 0
  rw [he,show (1 : CoordinateAut (Q484.CrystalFull.Letter σ) N) v = v from rfl,hv] at ht
  simp only [y,Function.update_self] at ht
  exact congrArg Subtype.val ht.symm

#print axioms pairRealTowerRho23
end Q484.JointCrystal
