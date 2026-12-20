import Q484.JointCrystal.Entry75Basis

namespace Q484.JointCrystal
open Q484.Crystal
variable {ι F K : Type} [Field F] [Field K] [Algebra F K]
local notation "M₂" => Matrix (Fin 2) (Fin 2)

theorem entry75Field (P : (M₂ F)ˣ) (X Y : M₂ K)
    (h : (algebraMap F K).mapMatrix P.val * Y = X * (algebraMap F K).mapMatrix P.val)
    (m : ι → K) (data : KatzOrbit F X ∧ AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => X ij.1 ij.2)) m) :
    Y.trace = X.trace ∧ Y.det = X.det ∧ KatzOrbit F Y ∧
      AlgebraicIndependent (IntermediateField.adjoin F
        (Set.range fun ij : Fin 2 × Fin 2 => Y ij.1 ij.2)) m := by
  refine ⟨?_, ?_, entry75Basis P X Y h data.1, entry75BasisMarks P X Y h m data.2⟩
  · have e := congrArg (fun Z : M₂ K => ((algebraMap F K).mapMatrix P.inv * Z).trace) h
    change ((algebraMap F K).mapMatrix P.inv * ((algebraMap F K).mapMatrix P.val * Y)).trace =
      ((algebraMap F K).mapMatrix P.inv * (X * (algebraMap F K).mapMatrix P.val)).trace at e
    rw [← mul_assoc, ← map_mul, P.inv_val, map_one, one_mul,
      Matrix.trace_mul_comm, mul_assoc, ← map_mul, P.val_inv, map_one, mul_one] at e
    exact e
  · have e := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm X.det] at e
    have unit : ((algebraMap F K).mapMatrix P.val).det * ((algebraMap F K).mapMatrix P.inv).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, P.val_inv, map_one, Matrix.det_one]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one unit) e

#print axioms entry75Field
end Q484.JointCrystal

