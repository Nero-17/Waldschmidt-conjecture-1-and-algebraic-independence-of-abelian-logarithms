import Q484.Katz.Entry77Scaled
import Q484.Katz.Entry77ScaleCalc
import Q484.Katz.Entry77JetShort

namespace Q484.Katz
open Q484.CrystalFull
attribute [local instance] powerSeriesCharZero

theorem entry77ScaledMatrix {σ : Type*} {K : Type} [NormedField K] [CharZero K]
    (c δ ρ : K) (hδ : δ ≠ 0) (hρ : ρ ≠ 0)
    (h : (entry77ScaledA c δ ρ ^ 3 - 27 * entry77ScaledB c δ ρ ^ 2).eval 0 ≠ 0) :
    let r := jetStandardBase (σ:=σ) (RingHom.id K) (entry77ScaledA c δ ρ) (entry77ScaledB c δ ρ) h
    let x := PowerSeries.C c + PowerSeries.C δ * PowerSeries.X
    let Z := !![PowerSeries.C ρ,0;0,-PowerSeries.C ρ⁻¹]
    Z * ((2*x*(x-1)*PowerSeries.C δ⁻¹) • !![r.α,r.β;-r.k,-r.α]) = entry77GaugeA x * Z := by
  intro r x Z
  obtain ⟨ha,hb,hc⟩ := entry77ScaledRates (σ:=σ) c δ ρ hδ hρ h
  have inv : PowerSeries.C ρ * PowerSeries.C ρ⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hρ,map_one]
  rw [map_pow] at hb
  exact entry77ScaleCalc x _ _ _ r.α r.β r.c r.k inv ha hb hc r.hk

#print axioms entry77ScaledMatrix
end Q484.Katz
