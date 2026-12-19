import Q484.JointCrystal.ManyNodeFinite

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

theorem manyNodeFiniteAct_fixed (g : L ≃ₐ[K] L)
    (fixed : ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
      g • x.val = x.val) :
    manyNodeFiniteAct d h N hn g = 1 := by
  have he (i : Option σ) : (d i).finiteMatrix N hn g = (d i).finiteMatrix N hn 1 := by
    apply Matrix.ext
    intro k j
    let x := ((d i).basis N hn).symm ((1 : Mat2 (ZMod N)) 0 j,(1 : Mat2 (ZMod N)) 1 j)
    have hh : torsionTranslate N g x = torsionTranslate N (1 : L ≃ₐ[K] L) x := by
      apply Subtype.ext
      change g • x.val = (1 : L ≃ₐ[K] L) • x.val
      rw [fixed i,one_smul]
    change (if k = 0 then ((d i).basis N hn (torsionTranslate N g x)).1 else
      ((d i).basis N hn (torsionTranslate N g x)).2) = _
    rw [hh]
    rfl
  rw [← map_one (manyNodeFiniteAct d h N hn)]
  apply LinearEquiv.ext
  intro x
  change (tensorMatrix (2*h) (leftFamily (fun i => (d i).finiteMatrix N hn g))).mulVec x =
    (tensorMatrix (2*h) (leftFamily (fun i => (d i).finiteMatrix N hn 1))).mulVec x
  simp only [he]

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M]

theorem manyNodeFiniteAct_descend
    (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val) :
    ∃! act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N,
      ∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N hn g := by
  let res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨act,ha⟩ := descend_finite_action res onto (manyNodeFiniteAct d h N hn)
    (fun g hg => manyNodeFiniteAct_fixed d h N hn g (fixed g hg))
  refine ⟨act,ha,?_⟩
  intro b hb
  apply MonoidHom.ext
  intro t
  obtain ⟨g,rfl⟩ := onto t
  exact (hb g).trans (ha g).symm

theorem manyNodeFiniteAct_agree
    (act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N)
    (ha : ∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N hn g)
    (p : Nat.Primes) (hp : p.val ∣ N) (g : L ≃ₐ[K] L) :
    reduceRepresentation hp act (g.restrictNormal M) = leftGalois d p h g := by
  change reduceAut hp (act (g.restrictNormal M)) = _
  rw [ha]
  exact manyNodeFiniteAct_reduce d h N hn p hp g

end
end Q484.JointCrystal
