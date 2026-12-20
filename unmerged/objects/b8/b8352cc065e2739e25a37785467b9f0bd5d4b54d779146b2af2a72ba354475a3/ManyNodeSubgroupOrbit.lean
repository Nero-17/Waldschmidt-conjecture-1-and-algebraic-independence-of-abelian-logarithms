import Q484.JointCrystal.ManyNodeOrbitSize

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

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [IsGalois K M] [NeZero N]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)


open scoped Classical

include fixed in
theorem manyNodeSubgroupOrbit [NumberField K] [Fintype (M ≃ₐ[K] M)]
    (S : AddSubgroup (Words σ h → ZMod N)) :
    (Finset.univ.image (fun g : M ≃ₐ[K] M =>
      S.map (manyNodeLayerAct d N M fixed h g).toAddEquiv.toAddMonoidHom)).card ≤
      N ^ (4 * (Fintype.card σ + 1)) := by
  let e := (Fintype.equivFin (Letter σ)).symm
  obtain ⟨U,_,hx,hsize⟩ := manyNodeOrbitSize d h N M fixed e
  have eq (g k : M ≃ₐ[K] M) (he : U g = U k) :
      manyNodeLayerAct d N M fixed h g = manyNodeLayerAct d N M fixed h k := by
    apply LinearEquiv.ext
    intro x
    apply (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)).injective
    rw [hx,hx,he]
  let f := fun g : M ≃ₐ[K] M =>
    S.map (manyNodeLayerAct d N M fixed h g).toAddEquiv.toAddMonoidHom
  have fac : Finset.univ.image f ⊆ (Finset.univ.image U).image
      (fun u => f (Function.invFun U u)) := by
    intro y hy
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨U g,Finset.mem_image_of_mem _ (Finset.mem_univ g),?_⟩
    dsimp only [f]
    rw [eq _ g (Function.invFun_eq ⟨g,rfl⟩)]
  exact (Finset.card_le_card fac).trans (Finset.card_image_le.trans hsize)

end
end Q484.JointCrystal
