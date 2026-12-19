import Q484.JointCrystal.ManyNodeLayer
import Q484.JointCrystal.CurveModel

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

def manyNodeLetterMatrix : (L ≃ₐ[K] L) →* Matrix (Letter σ) (Letter σ) (ZMod N) where
  toFun g := leftFamily (fun i => (d i).finiteMatrix N hn g)
  map_one' := by
    have one (i : Option σ) : (d i).finiteMatrix N hn 1 = 1 :=
      pureBlock_one N ((d i).basis N hn) 1 (Γ := L ≃ₐ[K] L)
    simp only [one,leftFamily_one]
  map_mul' g k := by simp only [CurveBetti.finiteMul,leftFamily_mul]

def manyNodeLetterAct : (L ≃ₐ[K] L) →* CoordinateAut (Letter σ) N where
  toFun g := {
    toLinearMap := (manyNodeLetterMatrix d N hn g).mulVecLin
    invFun := (manyNodeLetterMatrix d N hn g⁻¹).mulVec
    left_inv := by
      intro x
      change (manyNodeLetterMatrix d N hn g⁻¹).mulVec
        ((manyNodeLetterMatrix d N hn g).mulVec x) = x
      rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
    right_inv := by
      intro x
      change (manyNodeLetterMatrix d N hn g).mulVec
        ((manyNodeLetterMatrix d N hn g⁻¹).mulVec x) = x
      rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec] }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (manyNodeLetterMatrix d N hn 1).mulVec x = x
    rw [map_one,Matrix.one_mulVec]
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    change (manyNodeLetterMatrix d N hn (g*k)).mulVec x =
      (manyNodeLetterMatrix d N hn g).mulVec ((manyNodeLetterMatrix d N hn k).mulVec x)
    rw [Matrix.mulVec_mulVec,map_mul]

theorem manyNodeLetterAct_matrix (g : L ≃ₐ[K] L) :
    LinearMap.toMatrix' (manyNodeLetterAct d N hn g).toLinearMap =
      manyNodeLetterMatrix d N hn g := by
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [LinearMap.toMatrix'_mulVec]
  rfl

def manyNodeFrame (x : Letter σ → ZMod N) (i : Option σ) : Frame (ZMod N) :=
  Matrix.of fun a b => x (i,a,b)

theorem manyNodeFrame_act (g : L ≃ₐ[K] L) (x : Letter σ → ZMod N) (i : Option σ) :
    manyNodeFrame N (manyNodeLetterAct d N hn g x) i =
      pureBlock N ((d i).basis N hn) g (manyNodeFrame N x i) := by
  rw [(d i).finiteAction]
  ext a b
  let U := fun j => (d j).finiteMatrix N hn g
  change ((leftFamily U).mulVec x) (i,a,b) = (U i * manyNodeFrame N x i) a b
  have he (j : Letter σ) : leftFamily U (i,a,b) j =
      ∑ k : Fin 2, if j = (i,k,b) then U i a k else 0 := by
    rcases j with ⟨r,u,v⟩
    by_cases hr : i = r
    · subst r
      by_cases hv : b = v
      · subst v
        simp [leftFamily]
      · simp [leftFamily,hv,Ne.symm hv]
    · simp [leftFamily,hr,Ne.symm hr]
  simp only [Matrix.mulVec,dotProduct,he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end
end Q484.JointCrystal
