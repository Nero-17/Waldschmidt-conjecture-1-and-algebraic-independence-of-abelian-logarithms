import Q484.CrystalFull.JetStandardBase
import Q484.Katz.Entry77Gauge
namespace Q484.Katz
open Polynomial Q484.CrystalFull
noncomputable section
set_option maxHeartbeats 2200000
variable {F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

def entry77LegA (c : F) : Polynomial F :=
  let x := C c + X
  C (4/3:F) * (x^2-x+1)

def entry77LegB (c : F) : Polynomial F :=
  let x := C c + X
  C (4/27:F) * (x+1) * (2*x-1) * (x-2)

def entry77Flip {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1,0;0,-1]

theorem entry77LegDelta (c : F) :
    (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 = 16*c^2*(c-1)^2 := by
  simp [entry77LegA,entry77LegB]
  ring

theorem entry77LegDisc (c : F) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 ≠ 0 := by
  rw [entry77LegDelta]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (pow_ne_zero _ (sub_ne_zero.mpr hc1))

theorem entry77LegNumerators (c : F) :
    let x := C c + X
    let A := entry77LegA c
    let B := entry77LegB c
    let Δ := A^3 - 27*B^2
    3*(2*x*(x-1))*(-A^2*A.derivative + 18*B*B.derivative) = 4*Δ*(1-2*x) ∧
    (2*x*(x-1))*(-6*A*B.derivative + 9*A.derivative*B) = -(2*Δ) ∧
    3*A = 4*(x^2-x+1) := by
  dsimp only [entry77LegA,entry77LegB]
  refine ⟨?_,?_,?_⟩ <;> apply Polynomial.funext <;> intro t <;>
    simp [derivative_mul,derivative_pow] <;> ring


set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

theorem entry77LegRatesAux (t : K) (w : Bool → PowerSeries K) (hw0 : w false = PowerSeries.X)
    (hw : Polynomial.aeval (w false) (entry77LegA t ^ 3 - 27 * entry77LegB t ^ 2) * w true = 1) :
    let x := PowerSeries.C t + PowerSeries.X
    3*(2*x*(x-1))*MvPolynomial.aeval w (baseAlpha (entry77LegA t) (entry77LegB t)) = 1-2*x ∧
    (2*x*(x-1))*MvPolynomial.aeval w (baseBeta (entry77LegA t) (entry77LegB t)) = -1 ∧
    3 * Polynomial.aeval (w false) (entry77LegA t) = 4*(x^2-x+1) := by
  intro x
  let ev : Polynomial K →ₐ[K] PowerSeries K := Polynomial.aeval (w false)
  obtain ⟨ha,hb⟩ := baseConnection_eval w (entry77LegA t) (entry77LegB t) hw
  obtain ⟨h₁,h₂,h₃⟩ := entry77LegNumerators t
  have he : ev (C t + X) = x := by
    rw [map_add,show ev (C t) = PowerSeries.C t from Polynomial.aeval_C _ _,show ev X = _ from Polynomial.aeval_X _,hw0]
  have h₁' := congrArg ev h₁
  have h₂' := congrArg ev h₂
  have h₃' := congrArg ev h₃
  rw [map_mul,← ha] at h₁'
  rw [map_mul,← hb] at h₂'
  have hm : ev (2*(C t+X)*(C t+X-1)) = 2*x*(x-1) := by rw [map_mul,map_mul,map_ofNat,he,map_sub,map_one,he]
  have hc : ev (1-2*(C t+X)) = 1-2*x := by rw [map_sub,map_one,map_mul,map_ofNat,he]
  rw [map_mul,map_ofNat,hm,map_mul,hc,map_mul,map_ofNat] at h₁'
  rw [hm,map_neg,map_mul,map_ofNat] at h₂'
  unfold ev at h₁' h₂'
  rw [map_mul,map_ofNat,map_mul,map_ofNat,map_add,map_sub,map_pow,he,map_one] at h₃'
  have hn := left_ne_zero_of_mul_eq_one hw
  refine ⟨?_,?_,h₃'⟩
  · apply mul_left_cancel₀ (mul_ne_zero (by intro h; have hh := congrArg PowerSeries.constantCoeff h; norm_num [map_ofNat] at hh : (4:PowerSeries K) ≠ 0) hn)
    linear_combination h₁'
  · apply mul_left_cancel₀ (mul_ne_zero (by intro h; have hh := congrArg PowerSeries.constantCoeff h; norm_num [map_ofNat] at hh : (2:PowerSeries K) ≠ 0) hn)
    linear_combination h₂'

#print axioms entry77LegRatesAux
end
end Q484.Katz





