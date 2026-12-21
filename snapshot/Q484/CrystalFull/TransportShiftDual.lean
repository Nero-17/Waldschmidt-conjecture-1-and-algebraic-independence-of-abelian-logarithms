import Q484.CrystalFull.TransportShiftRates
import Q484.CrystalFull.TransportShortConnection

namespace Q484.CrystalFull
open Q484.Crystal TrivSqZeroExt
variable {S : Type*} [CommRing S]

def transportShiftPair (x y : S) : DualNumber S := ⟨x,y⟩

@[simp] theorem transportShiftPair_fst (x y : S) : (transportShiftPair x y).fst = x := rfl
@[simp] theorem transportShiftPair_snd (x y : S) : (transportShiftPair x y).snd = y := rfl

set_option maxHeartbeats 1350000 in
theorem transportShift_dual (c A B dc dA dB h₂ h₄ h₆ : S)
    (e₂ : 2*h₂ = 1) (e₄ : 4*h₄ = 1) (e₆ : 6*h₆ = 1)
    (α β h : DualNumber S) (M : Matrix (Fin 2) (Fin 2) S)
    (hh : 12*h = (transportShiftPair A 0)*β)
    (da : (transportShiftPair A dA)-(transportShiftPair A 0) = -4*α*(transportShiftPair A 0)-6*β*(transportShiftPair B 0))
    (db : (transportShiftPair B dB)-(transportShiftPair B 0) = -6*α*(transportShiftPair B 0)-4*(transportShiftPair A 0)*h)
    (mat : traceGauge (-(transportShiftPair c dc)) * traceTransportDual 1 M *
      traceGauge (transportShiftPair c 0) = !![1+α,β;-h,1-α]) :
    (A^3-27*B^2) • M = jetShiftForm c A B h₂ h₄ h₆ dc dA dB := by
  have a := congrArg snd da
  have b := congrArg snd db
  have t := congrArg snd hh
  have hn (n : ℕ) : (n : DualNumber S) = transportShiftPair (n:S) 0 := by
    apply TrivSqZeroExt.ext
    · exact fst_natCast n
    · exact snd_natCast n
  have t₄ : (4:DualNumber S) = transportShiftPair (4:S) 0 := by simpa using hn 4
  have t₆ : (6:DualNumber S) = transportShiftPair (6:S) 0 := by simpa using hn 6
  have t₁₂ : (12:DualNumber S) = transportShiftPair (12:S) 0 := by simpa using hn 12
  simp [t₄,t₆,t₁₂,DualNumber.snd_mul] at a b t
  have entry (i j : Fin 2) := congrArg (fun N : Matrix (Fin 2) (Fin 2) (DualNumber S) =>
    (N i j).snd) mat
  have m₀ := entry 0 0
  have m₁ := entry 0 1
  have m₂ := entry 1 0
  have m₃ := entry 1 1
  simp [traceGauge,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,DualNumber.snd_mul,Matrix.one_apply]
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
