import Q484.Katz.Entry77Jet

namespace Q484.Katz
open PowerSeries
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (u c δ : K)

def entry77ScaledX : entry77Ring u :=
  algebraMap K (entry77Ring u) c + algebraMap K (entry77Ring u) δ * entry77X u 0

theorem entry77ScaledX_val :
    (entry77ScaledX u c δ : PowerSeries K) = C c + C δ * X := by
  change C c + C δ * (C 0 + X) = _
  rw [map_zero,zero_add]

theorem entry77ScaledX_center : entry77Center u (entry77ScaledX u c δ) = c := by
  rw [entry77ScaledX,map_add,map_mul,entry77X_center,mul_zero,add_zero,AlgHom.commutes]
  rfl

theorem entry77ScaledX_endpoint : entry77Endpoint u (entry77ScaledX u c δ) = c + δ*u := by
  rw [entry77ScaledX,map_add,map_mul,entry77X_endpoint,zero_add,AlgHom.commutes,AlgHom.commutes]
  rfl

variable [CharZero K] [CompleteSpace K]

def entry77ScaledD : entry77Ring u →+ entry77Ring u where
  toFun a := 2*entry77ScaledX u c δ*(entry77ScaledX u c δ-1)*
    algebraMap K (entry77Ring u) δ⁻¹ * ⟨derivative a.val,entry77Derivative_mem u a⟩
  map_zero' := by
    apply Subtype.ext
    change (2*(entry77ScaledX u c δ : PowerSeries K)*((entry77ScaledX u c δ : PowerSeries K)-1)*
      C δ⁻¹)*derivative 0 = 0
    rw [map_zero,mul_zero]
  map_add' := by
    intro a b
    rw [← mul_add]
    congr 1
    exact Subtype.ext (map_add derivative a.val b.val)

theorem entry77ScaledD_apply (a : entry77Ring u) :
    (entry77ScaledD u c δ a : PowerSeries K) =
       2*(entry77ScaledX u c δ : PowerSeries K)*((entry77ScaledX u c δ : PowerSeries K)-1)*
         C δ⁻¹*derivative a.val := rfl

theorem entry77Scaled_prod (a b : entry77Ring u) :
    entry77ScaledD u c δ (a*b) = entry77ScaledD u c δ a * b + a * entry77ScaledD u c δ b := by
  apply Subtype.ext
  change (entry77ScaledD u c δ (a*b) : PowerSeries K) =
    (entry77ScaledD u c δ a : PowerSeries K) * b.val + a.val * (entry77ScaledD u c δ b : PowerSeries K)
  rw [entry77ScaledD_apply,entry77ScaledD_apply,entry77ScaledD_apply,
    show (a*b).val = a.val*b.val from rfl,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem entry77Scaled_dx (hδ : δ ≠ 0) :
    entry77ScaledD u c δ (entry77ScaledX u c δ) =
      2*entry77ScaledX u c δ*(entry77ScaledX u c δ-1) := by
  apply Subtype.ext
  rw [entry77ScaledD_apply,mul_assoc]
  have hx : derivative (entry77ScaledX u c δ).val = C δ := by
    rw [entry77ScaledX_val,map_add,Derivation.leibniz,derivative_C,derivative_C,
      derivative_X,smul_eq_mul,smul_eq_mul]
    ring
  rw [hx,← map_mul,inv_mul_cancel₀ hδ,map_one,mul_one]
  rfl

theorem entry77Scaled_dc (z : K) :
    entry77ScaledD u c δ (algebraMap K (entry77Ring u) z) = 0 := by
  apply Subtype.ext
  rw [entry77ScaledD_apply,show (algebraMap K (entry77Ring u) z).val = C z from rfl,
    derivative_C,mul_zero]
  rfl

theorem entry77Scaled_constant (hδ : δ ≠ 0) :
    ∀ a, entry77ScaledD u c δ a = 0 → entry77Endpoint u a = entry77Center u a := by
  intro a ha
  have hc : (C δ⁻¹ : PowerSeries K) ≠ 0 := by
    intro h
    exact inv_ne_zero hδ (by simpa using congrArg constantCoeff h)
  have hd : derivative a.val = 0 := by
    have h := congrArg Subtype.val ha
    rw [entry77ScaledD_apply,entry77ScaledX_val] at h
    have h₂ : (2 : PowerSeries K) ≠ 0 := by
      intro he
      apply (two_ne_zero : (2 : K) ≠ 0)
      simpa only [map_ofNat,map_zero] using congrArg (constantCoeff (R:=K)) he
    have hn : (C c + C δ * X : PowerSeries K) ≠ 0 := by
      intro he
      apply hδ
      simpa [coeff_C] using congrArg (coeff 1) he
    have hn' : (C c + C δ * X - 1 : PowerSeries K) ≠ 0 := by
      intro he
      apply hδ
      simpa [coeff_C] using congrArg (coeff 1) he
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ hn) hn') hc)
  apply entry77Jet_constant u c
  apply Subtype.ext
  change 2*(C c+X)*(C c+X-1)*derivative a.val = 0
  rw [hd,mul_zero]

#print axioms entry77Scaled_prod
#print axioms entry77Scaled_dx
#print axioms entry77Scaled_dc
#print axioms entry77Scaled_constant
#print axioms entry77ScaledX_center
#print axioms entry77ScaledX_endpoint
end
end Q484.Katz
