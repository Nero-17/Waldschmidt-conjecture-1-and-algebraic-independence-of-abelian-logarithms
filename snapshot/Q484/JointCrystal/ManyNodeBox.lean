import Q484.JointCrystal.ManyNodeOrdered
import Q484.JointCrystal.CurveBoxLabel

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

variable {m : ℕ} (e : Fin m ≃ Letter σ)
  (ρ : CoordinateAut (Letter σ) N)

private theorem manyNodeBoxMul (a b : CoordinateAut (Letter σ) N) (hab : a*b = 1) :
    (LinearMap.toMatrix' a.toLinearMap).submatrix e e *
      (LinearMap.toMatrix' b.toLinearMap).submatrix e e = 1 := by
  have he : a.toLinearMap.comp b.toLinearMap = LinearMap.id := by
    exact congrArg (fun c : CoordinateAut (Letter σ) N => c.toLinearMap) hab
  ext i j
  rw [Matrix.mul_apply]
  refine (Equiv.sum_comp e (fun l => LinearMap.toMatrix' a.toLinearMap (e i) l *
    LinearMap.toMatrix' b.toLinearMap l (e j))).trans ?_
  rw [← Matrix.mul_apply,← LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_id]
  simp [Matrix.one_apply]

def manyNodeBoxMatrix : (Matrix (Fin m) (Fin m) (ZMod N))ˣ where
  val := (LinearMap.toMatrix' ρ.toLinearMap).submatrix e e
  inv := (LinearMap.toMatrix' (ρ⁻¹).toLinearMap).submatrix e e
  val_inv := manyNodeBoxMul N e _ _ (mul_inv_cancel ρ)
  inv_val := manyNodeBoxMul N e _ _ (inv_mul_cancel ρ)

theorem manyNodeBoxWord (x : Words σ h → ZMod N) :
    targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)
        (orderedTensor (ZMod N) (Letter σ) (2*h) ρ x) =
      curveBoxAction (2*h) (manyNodeBoxMatrix N e ρ)
        (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e) x) := by
  rw [orderedTensor_apply,curveBoxAction_apply]
  funext i
  exact (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)
    (fun j : Words σ h =>
      (∏ t, LinearMap.toMatrix' ρ.toLinearMap (e (i t)) (j t)) * x j)).symm

theorem manyNodeBoxMap (S : AddSubgroup (Words σ h → ZMod N)) :
    let r := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)).toAddMonoidHom
    let a := (orderedTensor (ZMod N) (Letter σ) (2*h) ρ).toAddEquiv.toAddMonoidHom
    (S.map a).map r = (S.map r).map (curveBoxAction (2*h)
      (manyNodeBoxMatrix N e ρ)).toAddEquiv.toAddMonoidHom := by
  intro r a
  rw [AddSubgroup.map_map,AddSubgroup.map_map]
  apply congrArg (fun f => S.map f)
  apply AddMonoidHom.ext
  exact manyNodeBoxWord h N e ρ

theorem manyNodeBoxLabel [NeZero N] (β : Type) [Fintype β] [DecidableEq β]
    (κ : (ZMod N)ˣ) (S : AddSubgroup (Words σ h → ZMod N)) :
    let r := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin (2*h))) e)).toAddMonoidHom
    let a := (orderedTensor (ZMod N) (Letter σ) (2*h) ρ).toAddEquiv.toAddMonoidHom
    ∃ p : Subtype (allowedLabels β (S.map r : Set ((Fin (2*h) → Fin m) → ZMod N))) ≃
          Subtype (allowedLabels β ((S.map a).map r : Set ((Fin (2*h) → Fin m) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ (manyNodeBoxMatrix N e ρ).val l.val := by
  intro r a
  exact curveBoxLabelEquiv_of_eq β (manyNodeBoxMatrix N e ρ) κ (S.map r) ((S.map a).map r)
    (manyNodeBoxMap h N e ρ S)

end
end Q484.JointCrystal
