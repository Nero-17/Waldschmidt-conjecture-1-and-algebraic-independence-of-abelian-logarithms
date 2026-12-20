import Q484.HeightFull.RankFineActual

namespace Q484.Height
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime] {G X Y I T : Type} [AddCommGroup G] [AddCommGroup X]
  [AddCommGroup Y] [Module ℤ_[p] Y] [AddCommGroup T] [Module ℤ_[p] T]

noncomputable def rankFineNatural (u : G →+ Y) : (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] Y :=
  LinearMap.liftBaseChangeEquiv ℤ_[p] u.toIntLinearMap

@[simp] theorem rankFineNatural_tmul (u : G →+ Y) (a : ℤ_[p]) (g : G) :
    rankFineNatural p u (a ⊗ₜ[ℤ] g) = a • u g := rfl

theorem rankFineNatural_split [Fintype I] [DecidableEq I]
    (P : I → G) (actualPoint : G →+ X) (ι : X →+ Y)
    (d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (I → ℤ_[p]) × T)
    (ef : ∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0))
    (j : T → G) (et : ∀ t, d (1 ⊗ₜ[ℤ] j t) = (0,t))
    (τ : T →ₗ[ℤ_[p]] Y) (hτ : ∀ t, τ t = ι (actualPoint (j t))) :
    (rankFineActual P actualPoint ι τ).comp d.toLinearMap =
      rankFineNatural p (ι.comp actualPoint) := by
  let f := rankFineActual P actualPoint ι τ
  let g := (rankFineNatural p (ι.comp actualPoint)).comp d.symm.toLinearMap
  have free : f.comp (LinearMap.inl _ _ _) = g.comp (LinearMap.inl _ _ _) := by
    apply (Pi.basisFun ℤ_[p] I).ext
    intro i
    rw [Pi.basisFun_apply]
    change rankFineActual P actualPoint ι τ (Pi.single i 1,0) =
      rankFineNatural p (ι.comp actualPoint) (d.symm (Pi.single i 1,0))
    rw [rankFineActual_free, ← ef i, d.symm_apply_apply, rankFineNatural_tmul,one_smul]
    rfl
  have tor (t : T) : f (0,t) = g (0,t) := by
    change rankFineActual P actualPoint ι τ (0,t) =
      rankFineNatural p (ι.comp actualPoint) (d.symm (0,t))
    rw [rankFineActual_torsion, hτ, ← et t, d.symm_apply_apply, rankFineNatural_tmul,one_smul]
    rfl
  have eq : f = g := by
    apply LinearMap.ext
    rintro ⟨x,t⟩
    have hx : f (x,0) = g (x,0) := DFunLike.congr_fun free x
    rw [show (x,t) = (x,(0 : T)) + (0,t) by simp,map_add,map_add,hx,tor]
  apply LinearMap.ext
  intro z
  change f (d z) = _
  rw [eq]
  simp [g]

#print axioms rankFineNatural_split
end Q484.Height
