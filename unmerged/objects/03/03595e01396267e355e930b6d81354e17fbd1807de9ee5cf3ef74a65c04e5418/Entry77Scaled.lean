import Q484.CrystalFull.JetStandardBase
import Q484.Katz.Entry77Gauge
namespace Q484.Katz
open Polynomial Q484.CrystalFull
noncomputable section
set_option maxHeartbeats 2200000
variable {F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

def entry77ScaledA (c δ ρ : F) : Polynomial F :=
  let x := C c + C δ * X
  C ρ ^ 4 * C (4/3:F) * (x^2-x+1)

def entry77ScaledB (c δ ρ : F) : Polynomial F :=
  let x := C c + C δ * X
  C ρ ^ 6 * C (4/27:F) * (x+1) * (2*x-1) * (x-2)

theorem entry77ScaledDelta (c δ ρ : F) :
    (entry77ScaledA c δ ρ ^ 3 - 27 * entry77ScaledB c δ ρ ^ 2).eval 0 = ρ^12*16*c^2*(c-1)^2 := by
  simp [entry77ScaledA,entry77ScaledB]
  ring

theorem entry77ScaledDisc (c δ ρ : F) (hc : c ≠ 0) (hc1 : c ≠ 1) (hρ : ρ ≠ 0) :
    (entry77ScaledA c δ ρ ^ 3 - 27 * entry77ScaledB c δ ρ ^ 2).eval 0 ≠ 0 := by
  rw [entry77ScaledDelta]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hρ) (by norm_num)) (pow_ne_zero _ hc)) (pow_ne_zero _ (sub_ne_zero.mpr hc1))

theorem entry77ScaledNumerators (c δ ρ : F) (hδ : δ ≠ 0) (hρ : ρ ≠ 0) :
    let x := C c + C δ * X
    let A := entry77ScaledA c δ ρ
    let B := entry77ScaledB c δ ρ
    let Δ := A^3 - 27*B^2
    3*(2*x*(x-1)*C δ⁻¹)*(-A^2*A.derivative + 18*B*B.derivative) = 4*Δ*(1-2*x) ∧
    (2*x*(x-1)*C δ⁻¹)*(-6*A*B.derivative + 9*A.derivative*B) = -(2*Δ)*C (ρ⁻¹^2) ∧
    3*A = C ρ^4*4*(x^2-x+1) := by
  dsimp only [entry77ScaledA,entry77ScaledB]
  refine ⟨?_,?_,?_⟩ <;> apply Polynomial.funext <;> intro t <;>
    simp [derivative_mul,derivative_pow] <;> field_simp <;> ring


set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

theorem entry77ScaledRatesAux (t δ ρ : K) (hδ : δ ≠ 0) (hρ : ρ ≠ 0) (w : Bool → PowerSeries K) (hw0 : w false = PowerSeries.X)
    (hw : Polynomial.aeval (w false) (entry77ScaledA t δ ρ ^ 3 - 27 * entry77ScaledB t δ ρ ^ 2) * w true = 1) :
    let x := PowerSeries.C t + PowerSeries.C δ * PowerSeries.X
    3*(2*x*(x-1)*PowerSeries.C δ⁻¹)*MvPolynomial.aeval w (baseAlpha (entry77ScaledA t δ ρ) (entry77ScaledB t δ ρ)) = 1-2*x ∧
    (2*x*(x-1)*PowerSeries.C δ⁻¹)*MvPolynomial.aeval w (baseBeta (entry77ScaledA t δ ρ) (entry77ScaledB t δ ρ)) = -PowerSeries.C (ρ⁻¹^2) ∧
    3 * Polynomial.aeval (w false) (entry77ScaledA t δ ρ) = PowerSeries.C ρ^4*4*(x^2-x+1) := by
  intro x
  let ev : Polynomial K →ₐ[K] PowerSeries K := Polynomial.aeval (w false)
  obtain ⟨ha,hb⟩ := baseConnection_eval w (entry77ScaledA t δ ρ) (entry77ScaledB t δ ρ) hw
  obtain ⟨h₁,h₂,h₃⟩ := entry77ScaledNumerators t δ ρ hδ hρ
  have he : ev (C t + C δ * X) = x := by
    rw [map_add,show ev (C t) = PowerSeries.C t from Polynomial.aeval_C _ _,map_mul,show ev (C δ) = PowerSeries.C δ from Polynomial.aeval_C _ _,show ev X = _ from Polynomial.aeval_X _,hw0]
  have h₁' := congrArg ev h₁
  have h₂' := congrArg ev h₂
  have h₃' := congrArg ev h₃
  rw [map_mul,← ha] at h₁'
  rw [map_mul,← hb] at h₂'
  have hm : ev (2*(C t+C δ*X)*(C t+C δ*X-1)*C δ⁻¹) = 2*x*(x-1)*PowerSeries.C δ⁻¹ := by rw [map_mul,map_mul,map_mul,map_ofNat,he,map_sub,map_one,he,show ev (C δ⁻¹) = PowerSeries.C δ⁻¹ from Polynomial.aeval_C _ _]
  have hc : ev (1-2*(C t+C δ*X)) = 1-2*x := by rw [map_sub,map_one,map_mul,map_ofNat,he]
  rw [map_mul,map_ofNat,hm,map_mul,hc,map_mul,map_ofNat] at h₁'
  rw [hm,map_mul,map_neg,map_mul,map_ofNat,show ev (C (ρ⁻¹^2)) = PowerSeries.C (ρ⁻¹^2) from Polynomial.aeval_C _ _] at h₂'
  unfold ev at h₁' h₂'
  rw [map_mul,map_ofNat,map_mul,map_mul,map_pow,show ev (C ρ) = PowerSeries.C ρ from Polynomial.aeval_C _ _,map_ofNat,map_add,map_sub,map_pow,he,map_one] at h₃'
  have hn := left_ne_zero_of_mul_eq_one hw
  refine ⟨?_,?_,h₃'⟩
  · apply mul_left_cancel₀ (mul_ne_zero (by intro h; have hh := congrArg PowerSeries.constantCoeff h; norm_num [map_ofNat] at hh : (4:PowerSeries K) ≠ 0) hn)
    linear_combination h₁'
  · apply mul_left_cancel₀ (mul_ne_zero (by intro h; have hh := congrArg PowerSeries.constantCoeff h; norm_num [map_ofNat] at hh : (2:PowerSeries K) ≠ 0) hn)
    linear_combination h₂'

theorem entry77ScaledRates {σ : Type*} (c δ ρ : K) (hδ : δ ≠ 0) (hρ : ρ ≠ 0)
    (h : (entry77ScaledA c δ ρ ^ 3 - 27 * entry77ScaledB c δ ρ ^ 2).eval 0 ≠ 0) :
    let r := jetStandardBase (σ:=σ) (RingHom.id K) (entry77ScaledA c δ ρ) (entry77ScaledB c δ ρ) h
    let x := PowerSeries.C c + PowerSeries.C δ * PowerSeries.X
    let s := 2*x*(x-1)*PowerSeries.C δ⁻¹
    3*s*r.α = 1-2*x ∧ s*r.β = -PowerSeries.C (ρ⁻¹^2) ∧
      6*r.c = PowerSeries.C ρ^4*4*(x^2-x+1) := by
  intro r x s
  let φ := RingHom.id K
  have ea : entry77ScaledA c δ ρ = (entry77ScaledA c δ ρ).map φ := by simp [φ]
  have eb : entry77ScaledB c δ ρ = (entry77ScaledB c δ ρ).map φ := by simp [φ]
  let Δ := entry77ScaledA c δ ρ ^ 3 - 27 * entry77ScaledB c δ ρ ^ 2
  have hd : (Δ.map φ).eval 0 ≠ 0 := by simpa [φ,Δ] using h
  have hw : Polynomial.aeval (r.w false) Δ * r.w true = 1 := by
    have hΔ : Δ = Δ.map φ := by simp [φ]
    rw [hΔ]
    exact jetDisc_product _ hd
  obtain ⟨ha,hb,hc⟩ := entry77ScaledRatesAux c δ ρ hδ hρ r.w r.x hw
  generalize hwv : r.w = w at ha hb hc
  rw [ea,eb] at ha hb
  rw [ea] at hc
  rw [← hwv] at ha hb hc
  rw [r.x] at hc
  refine ⟨ha,hb,?_⟩
  let a := Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77ScaledA c δ ρ).map φ)
  have hh : 2 * r.c = a := by
    have ht : 2 * PowerSeries.C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat PowerSeries.C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
    change 2 * (a * PowerSeries.C (2:K)⁻¹) = a
    rw [mul_left_comm,ht,mul_one]
  change 3*a = PowerSeries.C ρ^4*4*(x^2-x+1) at hc
  rw [← hh] at hc
  linear_combination hc
#print axioms entry77ScaledRates
end
end Q484.Katz



