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

open Q484.Readout

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [IsGalois K M] [NeZero N]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)


include fixed in
theorem manyNodeBoxRepresentation [NumberField K] {m : ℕ} (e : Fin m ≃ Letter σ) :
    ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin m) (Fin m) (ZMod N))ˣ,
      (∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        (manyNodeLetterMatrix d N (NeZero.ne N) g).submatrix e e) ∧
      ∀ (g : M ≃ₐ[K] M) (x : Words σ h → ZMod N),
        targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)
          (manyNodeLayerAct d N M fixed h g x) =
        curveBoxAction (2*h) (U g)
          (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e) x) := by
  obtain ⟨ρ,hρ⟩ := manyNodeLetter_descend d N M fixed
  let U : (M ≃ₐ[K] M) →* (Matrix (Fin m) (Fin m) (ZMod N))ˣ := {
    toFun := fun g => manyNodeBoxMatrix N e (ρ g)
    map_one' := by
      rw [map_one]
      apply Units.ext
      change (LinearMap.toMatrix' (LinearMap.id (R:=ZMod N) (M:=Letter σ → ZMod N))).submatrix e e = 1
      rw [LinearMap.toMatrix'_id]
      ext i j
      simp [Matrix.one_apply]
    map_mul' := by
      intro g k
      rw [map_mul]
      apply Units.ext
      change (LinearMap.toMatrix' ((ρ g).toLinearMap.comp (ρ k).toLinearMap)).submatrix e e =
        (LinearMap.toMatrix' (ρ g).toLinearMap).submatrix e e *
        (LinearMap.toMatrix' (ρ k).toLinearMap).submatrix e e
      rw [LinearMap.toMatrix'_comp]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp e (fun l => LinearMap.toMatrix' (ρ g).toLinearMap (e i) l *
        LinearMap.toMatrix' (ρ k).toLinearMap l (e j))).symm }
  refine ⟨U,?_,?_⟩
  · intro g
    change (LinearMap.toMatrix' (ρ (g.restrictNormal M)).toLinearMap).submatrix e e = _
    rw [hρ,manyNodeLetterAct_matrix]
  · intro g x
    obtain ⟨G,hG⟩ := AlgEquiv.restrictNormalHom_surjective L g
    have he : G.restrictNormal M = g := hG
    rw [← he,manyNodeLayerAct_spec,manyNodeFiniteAct_ordered,← hρ]
    exact manyNodeBoxWord h N e _ x

end
end Q484.JointCrystal
