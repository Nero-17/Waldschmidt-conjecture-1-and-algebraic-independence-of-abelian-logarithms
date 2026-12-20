import Q484.SingleCrystal.WindowMatrixCup
import Q484.SignedOrders.StationPair
namespace Q484.JointCrystal
open Module Q484.Signed
noncomputable section
variable {K F M N : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem windowShortFrob (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (cmp : M ≃ₗ[K] N) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F) (a : ℤ) (p : ℕ)
    (inter : A.map (algebraMap F K) * LinearMap.toMatrix s r cmp.symm.toLinearMap =
      LinearMap.toMatrix s r cmp.symm.toLinearMap * LinearMap.toMatrix s s v)
    (det : (LinearMap.toMatrix r s cmp.toLinearMap).det = 1)
    (ht : A.trace = (a : F)) (hd : A.det = (p : F)) :
    Nonempty (CurveFrobenius r s cmp ((LinearMap.toMatrix r r).symm (A.map (algebraMap F K))) v A p) := by
  let f := (LinearMap.toMatrix r r).symm (A.map (algebraMap F K))
  have hf : LinearMap.toMatrix r r f = A.map (algebraMap F K) := LinearEquiv.apply_symm_apply _ _
  have eq : f.comp cmp.symm.toLinearMap = cmp.symm.toLinearMap.comp v := by
    apply (LinearMap.toMatrix s r).injective
    rw [LinearMap.toMatrix_comp s r r,LinearMap.toMatrix_comp s s r,hf,inter]
  obtain ⟨pair,pω,pη,pωη,pηω,hcup⟩ := windowMatrixCup r s cmp det
  obtain ⟨cup,alt,hs,hr⟩ := stationPair s r cmp (1 : K) one_ne_zero pair pω pη pωη pηω hcup
  refine ⟨⟨N,cmp,id,Function.injective_id,v,fun _ => rfl,?_,fun _ => rfl,?_,cup,alt,hs,hr,a,ht,hd⟩⟩
  · intro x
    apply cmp.symm.injective
    change cmp.symm (cmp (f x)) = cmp.symm (v (cmp x))
    rw [cmp.symm_apply_apply]
    change f x = (cmp.symm.toLinearMap.comp v) (cmp x)
    rw [← eq,LinearMap.comp_apply,LinearEquiv.coe_coe,cmp.symm_apply_apply]
  · intro j
    have h := r.sum_repr (f (r j))
    have col : ∀ i, r.repr (f (r j)) i = algebraMap F K (A i j) := fun i =>
      by simpa only [LinearMap.toMatrix_apply, Matrix.map_apply] using congrFun (congrFun hf i) j
    simp_rw [col] at h
    exact h.symm

#print axioms windowShortFrob
end
end Q484.JointCrystal
