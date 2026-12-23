import Q484.Crystal.TraceDet

namespace Q484.Crystal
open Polynomial
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

def n26DomainAndMarks {R : Type*} [CommRing R] (J : Ideal R) (ι : Type*) : Prop :=
  IsDomain (R ⧸ J) ∧ (J.map (MvPolynomial.C : R →+* MvPolynomial ι R)).IsPrime

theorem n26DomainAndMarks_of_prime {R : Type*} [CommRing R] (J : Ideal R) (ι : Type*)
    (h : J.IsPrime) : n26DomainAndMarks J ι := by
  letI : J.IsPrime := h
  constructor
  · infer_instance
  · have he := MvPolynomial.ker_map (σ := ι) (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker] at he
    rw [← he]
    exact RingHom.ker_isPrime _

def n26TraceDetResult {R : Type*} [CommRing R] (z x y t d : R) (ι : Type*) : Prop :=
  let J : Ideal R[X] := Ideal.span {C z * X - C x * C y - C d, C z + X - C t}
  J.IsPrime ∧ J.IsRadical ∧ n26DomainAndMarks J ι

private theorem n26TraceDetResult_of_kernel {R K : Type*} [CommRing R] [Field K]
    (g : R →+* K) (z x y t d : R) (ι : Type*)
    (hk : RingHom.ker g = Ideal.span {x*y - (z*(t-z)-d)}) :
    n26TraceDetResult z x y t d ι := by
  have hf := restoreTraceDet g (g (t-z)) z x y t d rfl hk
  unfold HasTraceDetIdeal at hf
  unfold n26TraceDetResult
  dsimp only
  rw [← hf]
  have h := RingHom.ker_isPrime (eval₂RingHom g (g (t-z)))
  exact ⟨h, h.isRadical, n26DomainAndMarks_of_prime _ ι h⟩

theorem n26Ideal {F : Type*} [Field F] (t d : F) (ι : Type*) :
    n26TraceDetResult (R := Polynomial (Polynomial (Polynomial F)))
      (C (C X)) (C X) X (C (C (C t))) (C (C (C d))) ι := by
  let i := algebraMap (Polynomial (Polynomial F)) (FractionRing (Polynomial (Polynomial F)))
  have hi : Function.Injective i := IsFractionRing.injective _ _
  let y := i (C (X * (C t - X) - C d)) / i X
  have hx : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hy : i X * y = i (C (X * (C t - X) - C d)) := mul_div_cancel₀ _ hx
  let g := eval₂RingHom i y
  have hker : RingHom.ker g = Ideal.span
      {C X * X - (C (C X) * (C (C (C t)) - C (C X)) - C (C (C d)))} := by
    simpa only [map_sub, map_mul] using surface_trace_det_kernel i hi t d y hy
  exact n26TraceDetResult_of_kernel g (C (C X)) (C X) X (C (C (C t))) (C (C (C d))) ι hker

#print axioms n26Ideal
end
end Q484.Crystal
