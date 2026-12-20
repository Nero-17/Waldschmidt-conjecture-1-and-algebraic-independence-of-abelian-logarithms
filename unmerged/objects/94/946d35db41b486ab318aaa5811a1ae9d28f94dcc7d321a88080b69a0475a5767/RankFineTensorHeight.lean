import Q484.HeightFull.RankFineMap
import Q484.HeightFull.RankCompatible
import Q484.Height.BernardiUniqueGlobal

namespace Q484.Height
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime] {I G T : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup G] [AddCommGroup T] [Module ℤ_[p] T]

theorem rankFineTensorHeight
    (basis : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G)) (P : I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = basis i)
    {b H : G → ℚ_[p]} (hh : BernardiNormalized b H)
    (B : LinearMap.BilinForm ℚ_[p] (I → ℚ_[p]))
    (entries : ∀ i k, B (Pi.single i 1) (Pi.single k 1) = heightPolar H (P i) (P k))
    (d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (I → ℤ_[p]) × T)
    (hd : ∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0)) :
    let J := rankFineMap p I T
    ∀ x y : G, B (J (d (1 ⊗ₜ[ℤ] x))) (J (d (1 ⊗ₜ[ℤ] y))) = heightPolar H x y := by
  intro J
  let ι : G →+ (I → ℚ_[p]) := {
    toFun := fun x => J (d (1 ⊗ₜ[ℤ] x))
    map_zero' := by simp
    map_add' := by intros; rw [TensorProduct.tmul_add, map_add, map_add] }
  have he (i : I) : ι (P i) = Pi.basisFun ℚ_[p] I i := by
    funext k
    simp [ι,J,hd,Pi.basisFun_apply,Pi.single_apply]
  exact (rankCompatible (Pi.basisFun ℚ_[p] I) P ι he basis hp (heightPolar H) (fun _ => 0)
    hh.polar.2.1 hh.polar.2.2.1 (by simp) B 0
    (by simpa only [Pi.basisFun_apply] using entries) (by simp)).1

noncomputable def rankFineTensorForm (B : LinearMap.BilinForm ℚ_[p] (I → ℚ_[p]))
    (d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (I → ℤ_[p]) × T) :
    (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] G) →ₗ[ℤ_[p]] ℚ_[p] :=
  let J := (rankFineMap p I T).comp d.toLinearMap
  { toFun := fun x => ((B (J x)).restrictScalars ℤ_[p]).comp J
    map_add' := by intros; ext; simp
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro y
      change B (J (c • x)) (J y) = c • B (J x) (J y)
      rw [map_smul,← IsScalarTower.algebraMap_smul ℚ_[p] c (J x),
        map_smul,LinearMap.smul_apply,IsScalarTower.algebraMap_smul] }

#print axioms rankFineTensorHeight
#print axioms rankFineTensorForm
end Q484.Height
