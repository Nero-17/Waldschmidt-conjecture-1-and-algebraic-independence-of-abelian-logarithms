import Q484.JointCrystal.Entry75TransportIndependent

namespace Q484.JointCrystal
open Module
variable {K F N : Type*} [Field K] [Field F] [AddCommGroup N] [Module K N]
local notation "Mat" => Matrix (Fin 2) (Fin 2)
local notation "IdN" => (LinearMap.id : N →ₗ[K] N)

noncomputable def entry75TargetColumn (s : Basis (Fin 2) K N) (ι : F →+* K)
    (A : Mat F) (B : Mat K) : N →ₗ[K] N :=
  (LinearMap.toMatrix s s).symm (B⁻¹ * A.map ι * B).transpose

theorem entry75TargetColumn_matrix (s : Basis (Fin 2) K N) (ι : F →+* K)
    (A : Mat F) (B : Mat K) :
    LinearMap.toMatrix s s (entry75TargetColumn s ι A B) =
      (B⁻¹ * A.map ι * B).transpose :=
  (LinearMap.toMatrix s s).apply_symm_apply _

theorem entry75TargetColumn_independent (s : Basis (Fin 2) K N) (ι : F →+* K)
    (A A' : Mat F) (B B' C : Mat K)
    (hc : C.det = 1) (bridge : B = C * B') (ref : C⁻¹ * A.map ι * C = A'.map ι) :
    entry75TargetColumn s ι A B = entry75TargetColumn s ι A' B' := by
  unfold entry75TargetColumn
  rw [entry75TransportIndependentMap ι A A' B B' C hc bridge ref]

theorem entry75TargetColumn_basis (s s' : Basis (Fin 2) K N) (ι : F →+* K)
    (A : Mat F) (B : Mat K) (hb : IsUnit B.det) :
    entry75TargetColumn s ι A B =
      entry75TargetColumn s' ι A (B * (LinearMap.toMatrix s s' IdN).transpose) := by
  let P := LinearMap.toMatrix s' s IdN
  let Q := LinearMap.toMatrix s s' IdN
  have pq : P * Q = 1 := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp,LinearMap.id_comp,LinearMap.toMatrix_id]
  have hi : (B * Q.transpose)⁻¹ = P.transpose * B⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc,← mul_assoc Q.transpose,← Matrix.transpose_mul,pq,
      Matrix.transpose_one,one_mul,Matrix.mul_nonsing_inv _ hb]
  apply (LinearMap.toMatrix s' s').injective
  have changeBasis (v : N →ₗ[K] N) :
      LinearMap.toMatrix s' s' v = Q * LinearMap.toMatrix s s v * P := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
    rfl
  rw [changeBasis (entry75TargetColumn s ι A B),entry75TargetColumn_matrix,
    entry75TargetColumn_matrix,hi]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,mul_assoc,Q]

#print axioms entry75TargetColumn_independent
#print axioms entry75TargetColumn_basis
end Q484.JointCrystal

