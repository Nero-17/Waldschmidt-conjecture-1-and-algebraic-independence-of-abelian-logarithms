import Mathlib

namespace Q484.HeightFull
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M ≃ₗ[ℂ] ℂ) (f : N ≃ₗ[ℂ] ℂ)

private theorem coord_eval (g : M →ₗ[ℂ] N) (x : M) :
    f (g x) = e x * f (g (e.symm 1)) := by
  have hx : e x • e.symm 1 = x := by
    apply e.injective
    simp
  calc
    _ = f (g (e x • e.symm 1)) := by rw [hx]
    _ = _ := by rw [map_smul, map_smul, smul_eq_mul]

noncomputable def actionPolarHomCoord : ℂ ≃ₗ[ℂ] (M →ₗ[ℂ] N) where
  toFun z := z • (f.symm.toLinearMap.comp e.toLinearMap)
  invFun g := f (g (e.symm 1))
  left_inv z := by simp
  right_inv g := by
    ext x
    apply f.injective
    simpa [mul_comm] using (coord_eval e f g x).symm
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem actionPolarHomCoord_eq (u : M) (v : N) (h : e u ≠ 0)
    (g : M →ₗ[ℂ] N) (hg : g u = v) :
    g = actionPolarHomCoord e f (f v / e u) := by
  apply (actionPolarHomCoord e f).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change f (g (e.symm 1)) = _
  rw [eq_div_iff h, mul_comm, ← coord_eval e f g u, hg]

end Q484.HeightFull

#print axioms Q484.HeightFull.actionPolarHomCoord_eq
