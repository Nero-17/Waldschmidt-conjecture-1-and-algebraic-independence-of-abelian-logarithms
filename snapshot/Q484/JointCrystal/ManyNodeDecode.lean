import Q484.JointCrystal.ManyNodeLetter

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

abbrev ManyNodePoints (E : Option σ → WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] (N : ℕ) :=
  ∀ i, Fin 2 → killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L))

def manyNodeDecode [NeZero N] : (Letter σ → ZMod N) ≃ ManyNodePoints E L N where
  toFun x i := curveModelPure N ((d i).basis N (NeZero.ne N)) (manyNodeFrame N x i)
  invFun y j := (curveModelPure N ((d j.1).basis N (NeZero.ne N))).symm (y j.1) j.2.1 j.2.2
  left_inv x := by
    funext j
    exact congrArg (fun A : Frame (ZMod N) => A j.2.1 j.2.2)
      ((curveModelPure N ((d j.1).basis N (NeZero.ne N))).symm_apply_apply
        (manyNodeFrame N x j.1))
  right_inv y := by
    funext i
    exact (curveModelPure N ((d i).basis N (NeZero.ne N))).apply_symm_apply (y i)

theorem manyNodeDecode_act [NeZero N] (g : L ≃ₐ[K] L) (x : Letter σ → ZMod N)
    (i : Option σ) (j : Fin 2) :
    manyNodeDecode d N (manyNodeLetterAct d N (NeZero.ne N) g x) i j =
      torsionTranslate N g (manyNodeDecode d N x i j) := by
  change curveModelPure N ((d i).basis N (NeZero.ne N))
    (manyNodeFrame N (manyNodeLetterAct d N (NeZero.ne N) g x) i) j = _
  rw [manyNodeFrame_act,curveModelPure_act]
  rfl

theorem manyNodeLetterAct_fixed [NeZero N] (g : L ≃ₐ[K] L)
    (fixed : ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
      g • x.val = x.val) :
    manyNodeLetterAct d N (NeZero.ne N) g = 1 := by
  apply LinearEquiv.ext
  intro x
  apply (manyNodeDecode d N).injective
  funext i j
  rw [manyNodeDecode_act]
  exact Subtype.ext (fixed i _)

end
end Q484.JointCrystal
