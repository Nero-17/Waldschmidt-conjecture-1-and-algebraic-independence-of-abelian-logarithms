import Q484.JointCrystal.Entry75Compare
namespace Q484.JointCrystal
open Module
variable {F K N : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
  [AddCommGroup N] [Module K N]
theorem entry75ShortComparison (s : Basis (Fin 2) K N) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (det : Bp.det = 1)
    (eq : A.map (algebraMap F K) * Bp = Bp * (LinearMap.toMatrix s s v).transpose) :
    ∃ (e : N ≃ₗ[K] N) (f : N →ₗ[K] N), Nonempty (CurveAction s s e f v A.transpose) ∧
      Bp = (LinearMap.toMatrix s s e.toLinearMap).transpose := by
  let L := Bp.transpose
  let f := (LinearMap.toMatrix s s).symm (A.transpose.map (algebraMap F K))
  let g := (LinearMap.toMatrix s s).symm L
  let h := (LinearMap.toMatrix s s).symm L⁻¹
  have dg : L.det = 1 := by rw [show L = Bp.transpose from rfl, Matrix.det_transpose,det]
  have unit : IsUnit L.det := dg.symm ▸ isUnit_one
  have hg : LinearMap.toMatrix s s g = L := (LinearMap.toMatrix s s).apply_symm_apply _
  have hh : LinearMap.toMatrix s s h = L⁻¹ := (LinearMap.toMatrix s s).apply_symm_apply _
  have gh : g.comp h = LinearMap.id := by
    apply (LinearMap.toMatrix s s).injective
    rw [LinearMap.toMatrix_comp s s s,hg,hh,Matrix.mul_nonsing_inv _ unit,LinearMap.toMatrix_id]
  have hg' : h.comp g = LinearMap.id := by
    apply (LinearMap.toMatrix s s).injective
    rw [LinearMap.toMatrix_comp s s s,hg,hh,Matrix.nonsing_inv_mul _ unit,LinearMap.toMatrix_id]
  let e : N ≃ₗ[K] N := LinearEquiv.ofLinear g h gh hg'
  have he : LinearMap.toMatrix s s e.toLinearMap = L := hg
  refine ⟨e,f,⟨entry75Compare s s e f v A ((LinearMap.toMatrix s s).apply_symm_apply _) ?_ ?_⟩,?_⟩
  · rw [he]
    have t := congrArg Matrix.transpose eq.symm
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul] at t
    exact t
  · rw [he,dg]
  · rw [he]; exact (Matrix.transpose_transpose _).symm

#print axioms entry75ShortComparison
end Q484.JointCrystal


