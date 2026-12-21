import Q484.Crystal.ExceptionNeroFirstVeluClassMatrix
import Q484.Signed.SigmaGenericAlgebraic
import Q484.Curve.DerivationAlgebraic

namespace Q484.Crystal.NeroFirstCopy
open Q484.Curve Q484.Signed
set_option maxHeartbeats 1800000

theorem firstVeluClassDerivation {k K : Type*} [Field k] [CharZero k]
    [Field K] [CharZero K] [Algebra k K] (A B : k) (x y : K)
    (tx : Transcendental k x)
    (eq : y^2 = 4*x^3-algebraMap k K A*x-algebraMap k K B) :
    ∃ D : Derivation k K K, D x = y ∧ D y = 6*x^2-algebraMap k K A/2 := by
  obtain ⟨δ,hδ⟩ := transcendental_field_derivation_unrestricted tx
  have h := congrArg δ eq
  have h4 : δ (4 : K) = 0 := by
    simpa only [map_ofNat] using δ.map_algebraMap (4 : k)
  simp only [pow_succ x 2, pow_two, Derivation.leibniz, smul_eq_mul, map_sub,
    hδ, h4, δ.map_algebraMap] at h
  refine ⟨y • δ, ?_, ?_⟩
  · change y * δ x = y
    rw [hδ, mul_one]
  · change y * δ y = _
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    linear_combination h

theorem firstVeluClassGeneric {k : Type*} [Field k] [CharZero k] (E : WeierstrassCurve k)
    [CharZero E.toAffine.FunctionField] (A B : k)
    (eq : (2 * traceGenericY E.toAffine)^2 =
      4*(traceGenericX E.toAffine)^3-algebraMap k E.toAffine.FunctionField A*
        traceGenericX E.toAffine-algebraMap k E.toAffine.FunctionField B) :
    ∃ D : Derivation k E.toAffine.FunctionField E.toAffine.FunctionField,
      D (traceGenericX E.toAffine) = 2 * traceGenericY E.toAffine ∧
      D (2 * traceGenericY E.toAffine) =
        6*(traceGenericX E.toAffine)^2-algebraMap k E.toAffine.FunctionField A/2 :=
  firstVeluClassDerivation A B _ _ (sigma_genericX_transcendental E) eq

#print axioms firstVeluClassGeneric
end Q484.Crystal.NeroFirstCopy
