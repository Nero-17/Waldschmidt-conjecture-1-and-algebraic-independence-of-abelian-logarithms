import Mathlib
namespace Q484.Crystal
open Module
theorem transport_shift_basis {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (r : Basis (Fin 2) K V) (s : Basis (Fin 2) K W)
    (C L : Matrix (Fin 2) (Fin 2) K) (lc : L*C = 1) (cl : C*L = 1) :
    ∃ cmp : V ≃ₗ[K] W, LinearMap.toMatrix s r cmp.symm.toLinearMap = C ∧
      LinearMap.toMatrix r s cmp.toLinearMap = L ∧
      ∀ (fcr : V →ₗ[K] V) (v : W →ₗ[K] W),
        LinearMap.toMatrix r r fcr * C = C * LinearMap.toMatrix s s v →
        ∀ x, v (cmp x) = cmp (fcr x) := by
  let g := (LinearMap.toMatrix r s).symm L
  let h := (LinearMap.toMatrix s r).symm C
  have hg : LinearMap.toMatrix r s g = L := (LinearMap.toMatrix r s).apply_symm_apply _
  have hh : LinearMap.toMatrix s r h = C := (LinearMap.toMatrix s r).apply_symm_apply _
  have gh : g.comp h = LinearMap.id := by
    apply (LinearMap.toMatrix s s).injective
    rw [LinearMap.toMatrix_comp s r s,hg,hh,lc,LinearMap.toMatrix_id]
  have hg' : h.comp g = LinearMap.id := by
    apply (LinearMap.toMatrix r r).injective
    rw [LinearMap.toMatrix_comp r s r,hg,hh,cl,LinearMap.toMatrix_id]
  let cmp : V ≃ₗ[K] W := LinearEquiv.ofLinear g h gh hg'
  refine ⟨cmp,hh,hg,?_⟩
  intro fcr v inter x
  have eq : fcr.comp h = h.comp v := by
    apply (LinearMap.toMatrix s r).injective
    rw [LinearMap.toMatrix_comp s r r,LinearMap.toMatrix_comp s s r,hh,inter]
  apply cmp.symm.injective
  change h (v (cmp x)) = cmp.symm (cmp (fcr x))
  rw [cmp.symm_apply_apply,← LinearMap.comp_apply,← eq,LinearMap.comp_apply]
  exact congrArg fcr (cmp.symm_apply_apply x)
#print axioms transport_shift_basis
end Q484.Crystal
