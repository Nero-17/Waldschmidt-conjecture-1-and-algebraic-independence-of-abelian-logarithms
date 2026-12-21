import Q484.JointCrystal.ManyNodeDecode

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout

theorem manyNodeFiniteAct_ordered (g : L ≃ₐ[K] L) :
    manyNodeFiniteAct d h N hn g =
      orderedTensor (ZMod N) (Letter σ) (2*h) (manyNodeLetterAct d N hn g) := by
  apply LinearEquiv.ext
  intro x
  rw [orderedTensor_apply,manyNodeLetterAct_matrix]
  rfl

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [IsGalois K M] [NeZero N]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)


include fixed in
theorem manyNodeLetter_descend :
    ∃ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Letter σ) N,
      ∀ g : L ≃ₐ[K] L, ρ (g.restrictNormal M) = manyNodeLetterAct d N (NeZero.ne N) g := by
  exact descend_finite_action (AlgEquiv.restrictNormalHom M)
    (AlgEquiv.restrictNormalHom_surjective L) (manyNodeLetterAct d N (NeZero.ne N))
    (fun g hg => manyNodeLetterAct_fixed d N g (fixed g hg))

theorem manyNodeLayer_ordered [NumberField K] :
    ∃ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Letter σ) N,
      (∀ (g : L ≃ₐ[K] L) x i j, manyNodeDecode d N (ρ (g.restrictNormal M) x) i j =
        torsionTranslate N g (manyNodeDecode d N x i j)) ∧
      manyNodeLayerAct d N M fixed h = (orderedTensor (ZMod N) (Letter σ) (2*h)).comp ρ := by
  obtain ⟨ρ,hρ⟩ := manyNodeLetter_descend d N M fixed
  refine ⟨ρ,?_,?_⟩
  · intro g x i j
    rw [hρ,manyNodeDecode_act]
  · apply MonoidHom.ext
    intro t
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L t
    change manyNodeLayerAct d N M fixed h (g.restrictNormal M) =
      orderedTensor (ZMod N) (Letter σ) (2*h) (ρ (g.restrictNormal M))
    rw [manyNodeLayerAct_spec,hρ,manyNodeFiniteAct_ordered]

end
end Q484.JointCrystal
