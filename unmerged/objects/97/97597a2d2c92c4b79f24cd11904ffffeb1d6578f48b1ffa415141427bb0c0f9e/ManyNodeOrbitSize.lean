import Q484.JointCrystal.ManyNodeRepresentation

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
theorem manyNodeOrbitSize [NumberField K] [Fintype (M ≃ₐ[K] M)] {m : ℕ}
    (e : Fin m ≃ Letter σ) :
    ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin m) (Fin m) (ZMod N))ˣ,
      (∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        (manyNodeLetterMatrix d N (NeZero.ne N) g).submatrix e e) ∧
      (∀ (g : M ≃ₐ[K] M) (x : Words σ h → ZMod N),
        targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)
          (manyNodeLayerAct d N M fixed h g x) =
        curveBoxAction (2*h) (U g)
          (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e) x)) ∧
      (Finset.univ.image U).card ≤ N ^ (4 * (Fintype.card σ + 1)) := by
  obtain ⟨U,hU,hx⟩ := manyNodeBoxRepresentation d h N M fixed e
  refine ⟨U,hU,hx,?_⟩
  let B := fun a : Option σ → Fin 2 → Fin 2 → ZMod N =>
    (leftFamily (fun i => Matrix.of (a i))).submatrix e e
  have sub : (Finset.univ.image U).image Units.val ⊆ Finset.univ.image B := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨G,hG⟩ := AlgEquiv.restrictNormalHom_surjective L g
    have he : G.restrictNormal M = g := hG
    rw [← he,hU]
    exact Finset.mem_image.mpr ⟨fun i j k => (d i).finiteMatrix N (NeZero.ne N) G j k,
      Finset.mem_univ _,rfl⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ Units.val_injective] at bound
  refine bound.trans ?_
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_option,← pow_mul]
  exact le_of_eq (by ring)

end
end Q484.JointCrystal
