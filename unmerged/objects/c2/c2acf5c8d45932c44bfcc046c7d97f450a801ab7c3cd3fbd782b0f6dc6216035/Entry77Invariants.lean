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

theorem entry77LegRates {σ : Type*} (φ : F →+* K) (c : F)
    (h : (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 ≠ 0) :
    let r := jetStandardBase (σ:=σ) φ (entry77LegA c) (entry77LegB c) h
    let x := PowerSeries.C (φ c) + PowerSeries.X
    3*(2*x*(x-1))*r.α = 1-2*x ∧ (2*x*(x-1))*r.β = -1 ∧
      6*r.c = 4*(x^2-x+1) := by
  intro r x
  have ea : entry77LegA (φ c) = (entry77LegA c).map φ := by
    simp [entry77LegA,Polynomial.map_ofNat,map_ofNat]
  have eb : entry77LegB (φ c) = (entry77LegB c).map φ := by
    simp [entry77LegB,Polynomial.map_ofNat,map_ofNat]
  let Δ := entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2
  have hd : (Δ.map φ).eval 0 ≠ 0 := by
    have eq : (Δ.map φ).eval 0 = φ (Δ.eval 0) := by
      simpa using (Polynomial.eval_map_apply φ Δ (0:F))
    rw [eq]
    exact (map_ne_zero φ).mpr h
  have hw : Polynomial.aeval (r.w false) (entry77LegA (φ c)^3-27*entry77LegB (φ c)^2) * r.w true = 1 := by
    have hΔ : entry77LegA (φ c)^3-27*entry77LegB (φ c)^2 = Δ.map φ := by
      simp only [ea,eb,Δ,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,map_ofNat]
    rw [hΔ]
    exact jetDisc_product _ hd
  obtain ⟨ha,hb,hc⟩ := entry77LegRatesAux (φ c) r.w r.x hw
  rw [ea,eb] at ha hb
  rw [ea,r.x] at hc
  refine ⟨ha,hb,?_⟩
  let a := Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegA c).map φ)
  have hh : 2 * r.c = a := by
    have ht : 2 * PowerSeries.C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat PowerSeries.C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
    change 2 * (a * PowerSeries.C (2:K)⁻¹) = a
    rw [mul_left_comm,ht,mul_one]
  change 3*a = 4*(x^2-x+1) at hc
  rw [← hh] at hc
  linear_combination hc
#print axioms entry77LegRates
end
end Q484.Katz

