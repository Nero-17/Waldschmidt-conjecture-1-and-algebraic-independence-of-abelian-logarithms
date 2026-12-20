import Q484.JointCrystal.Entry75BasisActual
import Q484.JointCrystal.Entry75Field
namespace Q484.JointCrystal
open Module Q484.Crystal
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]
  (F : Type) [Field F] [Algebra F K] (s s' : Basis (Fin 2) K N) (v : N →ₗ[K] N)
local notation "T" => Matrix.transpose (LinearMap.toMatrix s s v)
local notation "Y" => Matrix.transpose (LinearMap.toMatrix s' s' v)

theorem entry75RowBasis {ι : Type} (m : ι → K)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (data : KatzOrbit F T ∧ AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => (T) ij.1 ij.2)) m) :
    (Y).trace = (T).trace ∧ (Y).det = (T).det ∧ KatzOrbit F Y ∧
      AlgebraicIndependent (IntermediateField.adjoin F
        (Set.range fun ij : Fin 2 × Fin 2 => (Y) ij.1 ij.2)) m := by
  obtain ⟨P, _, basis⟩ := entry75BasisActual F s s' v alg
  let Q : (Matrix (Fin 2) (Fin 2) F)ˣ :=
    ⟨P.inv.transpose,P.val.transpose,by rw [← Matrix.transpose_mul,P.val_inv,Matrix.transpose_one],
      by rw [← Matrix.transpose_mul,P.inv_val,Matrix.transpose_one]⟩
  refine entry75Field Q T Y ?_ m data
  have h := congrArg Matrix.transpose basis
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
  have eq : (algebraMap F K).mapMatrix Q.inv = ((algebraMap F K).mapMatrix P.val).transpose := rfl
  rw [← eq] at h
  calc
    _ = (algebraMap F K).mapMatrix Q.val * (Y * (algebraMap F K).mapMatrix Q.inv) *
        (algebraMap F K).mapMatrix Q.val := by
      rw [mul_assoc, mul_assoc, ← map_mul, Q.inv_val, map_one, mul_one]
    _ = _ := by rw [h, ← mul_assoc, ← map_mul, Q.val_inv, map_one, one_mul]

#print axioms entry75RowBasis
end Q484.JointCrystal
