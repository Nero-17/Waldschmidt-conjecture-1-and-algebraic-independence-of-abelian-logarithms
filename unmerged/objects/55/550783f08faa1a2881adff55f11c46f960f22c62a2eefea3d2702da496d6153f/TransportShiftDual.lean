import Q484.CrystalFull.TransportShiftRates
import Q484.CrystalFull.TransportShortConnection

namespace Q484.CrystalFull
open Q484.Crystal TrivSqZeroExt
variable {S : Type*} [CommRing S]

set_option maxHeartbeats 1350000 in
theorem transportShift_dual (c A B dc dA dB h₂ h₄ h₆ : S)
    (e₂ : 2*h₂ = 1) (e₄ : 4*h₄ = 1) (e₆ : 6*h₆ = 1)
    (α β h : DualNumber S) (M : Matrix (Fin 2) (Fin 2) S)
    (hh : 12*h = (⟨A,0⟩ : DualNumber S)*β)
    (da : (⟨A,dA⟩ : DualNumber S)-⟨A,0⟩ = -4*α*⟨A,0⟩-6*β*⟨B,0⟩)
    (db : (⟨B,dB⟩ : DualNumber S)-⟨B,0⟩ = -6*α*⟨B,0⟩-4*(⟨A,0⟩ : DualNumber S)*h)
    (mat : traceGauge (-(⟨c,dc⟩ : DualNumber S)) * traceTransportDual 1 M *
      traceGauge (⟨c,0⟩ : DualNumber S) = !![1+α,β;-h,1-α]) :
    (A^3-27*B^2) • M = jetShiftForm c A B h₂ h₄ h₆ dc dA dB := by
  have a := congrArg snd da
  have b := congrArg snd db
  have t := congrArg snd hh
  simp [DualNumber.snd_mul] at a b t
  have entry (i j : Fin 2) := congrArg (fun N : Matrix (Fin 2) (Fin 2) (DualNumber S) =>
    (N i j).snd) mat
  have m₀ := entry 0 0
  have m₁ := entry 0 1
  have m₂ := entry 1 0
  have m₃ := entry 1 1
  simp [traceGauge,Matrix.mul_apply,Fin.sum_univ_two,DualNumber.snd_mul,Matrix.one_apply]
    at m₀ m₁ m₂ m₃
  apply transportShift_rates c A B dc dA dB α.snd β.snd h.snd h₂ h₄ h₆ e₂ e₄ e₆
  · linear_combination t
  · linear_combination a
  · linear_combination b
  · linear_combination m₀
  · exact m₁
  · linear_combination m₂
  · linear_combination m₃

end Q484.CrystalFull
