import Q484.JointCrystal.ManyNodeBox

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout Q484.Smooth Q484.Corners

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M] [NeZero N]
  (act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N)
  (ha : ∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g)

include ha in
theorem manyNodeLayerBox {m : ℕ} (e : Fin m ≃ Letter σ)
    (S : AddSubgroup (Words σ h → ZMod N)) (g : M ≃ₐ[K] M) :
    let r := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)).toAddMonoidHom
    let a := (act g).toAddEquiv.toAddMonoidHom
    ∃ G : L ≃ₐ[K] L, G.restrictNormal M = g ∧
      ∃ U : (Matrix (Fin m) (Fin m) (ZMod N))ˣ,
        U.val = (manyNodeLetterMatrix d N (NeZero.ne N) G).submatrix e e ∧
        (S.map a).map r = (S.map r).map (curveBoxAction (2*h) U).toAddEquiv.toAddMonoidHom ∧
        ∀ (β : Type) [Fintype β] [DecidableEq β] (κ : (ZMod N)ˣ),
          ∃ p : Subtype (allowedLabels β (S.map r : Set ((Fin (2*h) → Fin m) → ZMod N))) ≃
                Subtype (allowedLabels β ((S.map a).map r : Set ((Fin (2*h) → Fin m) → ZMod N))),
            ∀ l, (p l).val = globalRelabel κ U.val l.val := by
  obtain ⟨G,hG⟩ := AlgEquiv.restrictNormalHom_surjective L g
  have he : G.restrictNormal M = g := hG
  rw [← he,ha,manyNodeFiniteAct_ordered]
  intro r a
  let ρ := manyNodeLetterAct d N (NeZero.ne N) G
  refine ⟨G,rfl,manyNodeBoxMatrix N e ρ,?_,manyNodeBoxMap h N e ρ S,?_⟩
  · exact congrArg (fun B : Matrix (Letter σ) (Letter σ) (ZMod N) => B.submatrix e e)
      (manyNodeLetterAct_matrix d N (NeZero.ne N) G)
  · intro β _ _ κ
    exact manyNodeBoxLabel h N e ρ β κ S

end
end Q484.JointCrystal
