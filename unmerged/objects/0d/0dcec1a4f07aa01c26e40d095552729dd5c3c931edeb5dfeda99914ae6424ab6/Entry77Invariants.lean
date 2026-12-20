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


theorem entry77LegRates {σ : Type*} (φ : F →+* K) (c : F)
    (h : (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 ≠ 0) :
    let r := jetStandardBase (σ:=σ) φ (entry77LegA c) (entry77LegB c) h
    let x := PowerSeries.C (φ c) + PowerSeries.X
    3*(2*x*(x-1))*r.α = 1-2*x ∧ (2*x*(x-1))*r.β = -1 ∧
      6*r.c = 4*(x^2-x+1) := by
  intro r x
  let A := (entry77LegA c).map φ
  let B := (entry77LegB c).map φ
  let Δ := A^3-27*B^2
  let ev : Polynomial K →ₐ[K] PowerSeries K := Polynomial.aeval (PowerSeries.X : PowerSeries K)
  have e : (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).map φ = Δ := by
    simp [Δ,A,B,Polynomial.map_ofNat]
  have hd : Δ.eval 0 ≠ 0 := by
    rw [← e]
    simpa using (show ((entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).map φ).eval (φ 0) ≠ 0 from
      by rw [Polynomial.eval_map_apply]; exact (map_ne_zero φ).mpr h)
  have hw : ev Δ * r.w true = 1 := by
    change ev Δ * jetDiscSeries ((entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).map φ) true = 1
    rw [e]
    exact jetDisc_product _ hd
  obtain ⟨ha,hb⟩ := baseConnection_eval r.w A B hw
  change 4 * ev Δ * r.α = ev (-A^2*A.derivative + 18*B*B.derivative) at ha
  change 2 * ev Δ * r.β = ev (-6*A*B.derivative + 9*A.derivative*B) at hb
  obtain ⟨h₁,h₂,h₃⟩ := entry77LegNumerators (φ c)
  have ea : entry77LegA (φ c) = A := by simp [A,entry77LegA,Polynomial.map_ofNat]
  have eb : entry77LegB (φ c) = B := by simp [B,entry77LegB,Polynomial.map_ofNat]
  rw [ea,eb] at h₁ h₂
  rw [ea] at h₃
  have he : ev (C (φ c) + X) = x := by simp [ev,x,Algebra.algebraMap_self]
  have h₁' := congrArg ev h₁
  have h₂' := congrArg ev h₂
  have h₃' := congrArg ev h₃
  change ev (3*(2*(C (φ c)+X)*(C (φ c)+X-1))*(-A^2*A.derivative + 18*B*B.derivative)) =
    ev (4*Δ*(1-2*(C (φ c)+X))) at h₁'
  change ev ((2*(C (φ c)+X)*(C (φ c)+X-1))*(-6*A*B.derivative + 9*A.derivative*B)) = ev (-(2*Δ)) at h₂'
  rw [map_mul,← ha] at h₁'
  rw [map_mul,← hb] at h₂'
  simp only [map_mul,map_ofNat,map_sub,map_one,he,map_neg] at h₁' h₂'
  rw [map_mul,map_ofNat,map_mul,map_ofNat,map_add,map_sub,map_pow,he,map_one] at h₃'
  have hn := left_ne_zero_of_mul_eq_one hw
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:PowerSeries K) ≠ 0) hn)
    linear_combination h₁'
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:PowerSeries K) ≠ 0) hn)
    linear_combination h₂'
  · have hh : 2 * r.c = ev A := by
      have ht : 2 * PowerSeries.C (2:K)⁻¹ = 1 := by
        rw [← map_ofNat PowerSeries.C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
      change 2 * (ev A * PowerSeries.C (2:K)⁻¹) = ev A
      rw [mul_left_comm,ht,mul_one]
    rw [← hh] at h₃'
    linear_combination h₃'

#print axioms entry77LegRates
end
end Q484.Katz

