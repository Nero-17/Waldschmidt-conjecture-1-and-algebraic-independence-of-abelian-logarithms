import Q484.JointCrystal.ManyNodeBox
import Q484.JointCrystal.CurveBoxDual
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Matrix
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ] {d N : ℕ}
    (h : Fin d ≃ Letter σ)

attribute [local instance] primeFact weierstrassAction
theorem pureBoxTransport (ρ : CoordinateAut (Letter σ) N) (x : Fin d → ZMod N) :
    (curveBoxTransport (manyNodeBoxMatrix N h ρ).val
      (manyNodeBoxMatrix N h ρ).isUnit x) ∘ h.symm = ρ (x ∘ h.symm) := by
  rw [curveBoxTransport_apply]
  funext i
  have he := Equiv.sum_comp h (fun j => LinearMap.toMatrix' ρ.toLinearMap i j * (x ∘ h.symm) j)
  change ∑ j, LinearMap.toMatrix' ρ.toLinearMap (h (h.symm i)) (h j) * x j = _
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
  rw [Equiv.apply_symm_apply,he]
  change (LinearMap.toMatrix' ρ.toLinearMap *ᵥ (x ∘ h.symm)) i = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem pureBoxDecode [NeZero N]
    {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
    {E : Option σ → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) L)
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Letter σ) N)
    (hρ : ∀ g : L ≃ₐ[K] L, ρ (g.restrictNormal M) = manyNodeLetterAct betti N (NeZero.ne _) g)
    (g : L ≃ₐ[K] L) (x : Fin d → ZMod N) (i : Option σ) (j : Fin 2) :
    let U := manyNodeBoxMatrix N h (ρ (g.restrictNormal M))
    manyNodeDecode betti N ((curveBoxTransport U.val U.isUnit x) ∘ h.symm) i j =
      torsionTranslate N g (manyNodeDecode betti N (x ∘ h.symm) i j) := by
  dsimp only
  rw [pureBoxTransport,hρ,manyNodeDecode_act]

#print axioms pureBoxTransport
#print axioms pureBoxDecode
end
end Q484.JointCrystal
