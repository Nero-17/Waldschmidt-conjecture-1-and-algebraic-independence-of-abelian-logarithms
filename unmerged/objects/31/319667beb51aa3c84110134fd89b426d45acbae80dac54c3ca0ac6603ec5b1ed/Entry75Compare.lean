import Q484.JointCrystal.Entry75Action
import Q484.SingleCrystal.Frobenius

namespace Q484.JointCrystal
open Module
noncomputable section
variable {K F M N : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F)
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

def entry75Compare
    (cols : LinearMap.toMatrix r r f = A.transpose.map (algebraMap F K))
    (inter : T * L = L * A.transpose.map (algebraMap F K))
    (det : (L).det = 1) : CurveAction r s e f v A.transpose where
  crystal := N
  reference := e
  target := id
  injective := Function.injective_id
  action := v
  compare _ := rfl
  ref_action := by
    rw [← cols,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp] at inter
    have h := (LinearMap.toMatrix r s).injective inter
    exact fun x => (LinearMap.congr_fun h x).symm
  target_action _ := rfl
  columns := by
    intro j
    have h (i : Fin 2) : algebraMap F K (A.transpose i j) = r.repr (f (r j)) i := by
      simpa only [LinearMap.toMatrix_apply,Matrix.map_apply] using
        congrArg (fun P => P i j) cols.symm
    simp_rw [h]
    exact (r.sum_repr _).symm
  cup := LinearMap.mk₂ K
    (fun x y : N => s.repr x 0 * s.repr y 1 - s.repr x 1 * s.repr y 0)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  alt := by intro x; simp [mul_comm]
  norm_target := by simp
  norm_ref := by
    simpa only [Matrix.det_fin_two,LinearMap.toMatrix_apply,LinearEquiv.coe_coe,
      LinearMap.mk₂_apply,mul_comm] using det

def CurveFrobenius.toCurveAction {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N}
    {e : M ≃ₗ[K] N} {f : M →ₗ[K] M} {v : N →ₗ[K] N}
    {A : Matrix (Fin 2) (Fin 2) F} {p : ℕ} (h : CurveFrobenius r s e f v A p) :
    CurveAction r s e f v A :=
  ⟨h.crystal,h.reference,h.target,h.injective,h.frob,h.compare,h.ref_frob,h.target_frob,
    h.columns,h.cup,h.alt,h.norm_target,h.norm_ref⟩

#print axioms entry75Compare
#print axioms CurveFrobenius.toCurveAction
end
end Q484.JointCrystal
