import Q484.Katz.Entry77Analytic
import Q484.Katz.Entry77JetScale

namespace Q484.Katz
open PowerSeries
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    (u c δ : K)

theorem entry77Rescale_X :
    entry77Rescale u δ (entry77X (δ*u) c) = entry77ScaledX u c δ := by
  apply Subtype.ext
  have h : rescale δ (C c) = C c := by
    ext n
    rw [coeff_rescale,coeff_C]
    split_ifs with hn
    · subst n
      simp
    · simp
  change rescale δ (C c + X) = (entry77ScaledX u c δ : PowerSeries K)
  rw [map_add,h,rescale_X,entry77ScaledX_val]

theorem entry77Rescale_D (hδ : δ ≠ 0) (f : entry77Ring (δ*u)) :
    entry77ScaledD u c δ (entry77Rescale u δ f) =
      entry77Rescale u δ (entry77JetD (δ*u) c f) := by
  have hd : derivative (rescale δ f.val) = C δ * rescale δ (derivative f.val) := by
    ext n
    rw [coeff_derivative,coeff_rescale,coeff_C_mul,coeff_rescale,coeff_derivative,pow_succ]
    ring
  have hx : rescale δ (entry77X (δ*u) c).val = (entry77ScaledX u c δ).val :=
    congrArg Subtype.val (entry77Rescale_X u c δ)
  apply Subtype.ext
  rw [entry77ScaledD_apply]
  change 2*(entry77ScaledX u c δ).val*((entry77ScaledX u c δ).val-1)*C δ⁻¹*
    derivative (rescale δ f.val) =
    rescale δ (2*(entry77X (δ*u) c).val*((entry77X (δ*u) c).val-1)*derivative f.val)
  rw [hd,map_mul,map_mul,map_mul,map_ofNat,hx,map_sub,hx,map_one,mul_assoc,
    ← mul_assoc (C δ⁻¹),← map_mul,inv_mul_cancel₀ hδ,map_one,one_mul]

theorem entry77Rescale_ode (hδ : δ ≠ 0) (f : entry77Ring (δ*u))
    (hf : entry77JetD (δ*u) c (entry77JetD (δ*u) c f) =
      -(entry77X (δ*u) c*(entry77X (δ*u) c-1))*f) :
    entry77ScaledD u c δ (entry77ScaledD u c δ (entry77Rescale u δ f)) =
      -(entry77ScaledX u c δ*(entry77ScaledX u c δ-1))*entry77Rescale u δ f := by
  rw [entry77Rescale_D u c δ hδ,entry77Rescale_D u c δ hδ,hf,map_mul,map_neg,map_mul,
    map_sub,map_one,entry77Rescale_X]

#print axioms entry77Rescale_ode
end Q484.Katz

