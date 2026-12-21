import Q484.CrystalFull.ManySimultaneous
import Q484.Upper.Dual

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

def manyNodeFiniteMatrix : (L ≃ₐ[K] L) →* Matrix (Words σ h) (Words σ h) (ZMod N) where
  toFun g := tensorMatrix (2*h) (leftFamily (fun i => (d i).finiteMatrix N hn g))
  map_one' := by
    have one (i : Option σ) : (d i).finiteMatrix N hn 1 = 1 :=
      pureBlock_one N ((d i).basis N hn) 1 (Γ := L ≃ₐ[K] L)
    simp only [one,leftFamily_one,tensorMatrix_one]
  map_mul' g k := by simp only [CurveBetti.finiteMul,leftFamily_mul,tensorMatrix_mul]

def manyNodeFiniteAct : (L ≃ₐ[K] L) →* CoordinateAut (Words σ h) N where
  toFun g := {
    toLinearMap := (manyNodeFiniteMatrix d h N hn g).mulVecLin
    invFun := (manyNodeFiniteMatrix d h N hn g⁻¹).mulVec
    left_inv := by
      intro x
      change (manyNodeFiniteMatrix d h N hn g⁻¹).mulVec
        ((manyNodeFiniteMatrix d h N hn g).mulVec x) = x
      rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
    right_inv := by
      intro x
      change (manyNodeFiniteMatrix d h N hn g).mulVec
        ((manyNodeFiniteMatrix d h N hn g⁻¹).mulVec x) = x
      rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec] }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (manyNodeFiniteMatrix d h N hn 1).mulVec x = x
    rw [map_one,Matrix.one_mulVec]
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    change (manyNodeFiniteMatrix d h N hn (g*k)).mulVec x =
      (manyNodeFiniteMatrix d h N hn g).mulVec ((manyNodeFiniteMatrix d h N hn k).mulVec x)
    rw [Matrix.mulVec_mulVec,map_mul]

theorem manyNodeFiniteMatrix_reduce (p : Nat.Primes) (hp : p.val ∣ N) (g : L ≃ₐ[K] L) :
    (manyNodeFiniteMatrix d h N hn g).map (ZMod.castHom hp (ZMod p.val)) =
      leftMatrix d p h g := by
  change (tensorMatrix (2*h) (leftFamily (fun i => (d i).finiteMatrix N hn g))).map _ =
    tensorMatrix (2*h) (leftFamily (fun i => (reducedPair d p i g).val))
  rw [tensorMatrix_map]
  apply congrArg (tensorMatrix (2*h))
  ext i j
  simp only [Matrix.map_apply,leftFamily,Matrix.of_apply]
  split
  · rw [reducedPair_matrix]
    exact congrArg (fun A : Frame (ZMod p.val) => A i.2.1 j.2.1)
      ((d i.1).finiteReduce p.property.ne_zero hn hp g)
  · exact map_zero _

theorem manyNodeFiniteAct_reduce (p : Nat.Primes) (hp : p.val ∣ N) (g : L ≃ₐ[K] L) :
    reduceRepresentation hp (manyNodeFiniteAct d h N hn) g = leftGalois d p h g := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨x,rfl⟩ := residueMap_surjective _ hp v
  change reduceAut hp (manyNodeFiniteAct d h N hn g) (residueMap _ hp x) =
    (leftMatrix d p h g).mulVec (residueMap _ hp x)
  rw [reduceAut_apply]
  change residueMap _ hp ((manyNodeFiniteMatrix d h N hn g).mulVec x) = _
  rw [residue_mulVec,manyNodeFiniteMatrix_reduce]

end
end Q484.JointCrystal
