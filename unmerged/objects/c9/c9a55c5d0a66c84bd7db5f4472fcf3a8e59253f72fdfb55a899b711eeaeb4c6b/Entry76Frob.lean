import Q484.Katz.Entry76FrobModel
import Q484.Katz.Entry76FrobCount

namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1200000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem frob11_of_goodReductionTrace (h : G.goodReductionTrace11) : G.frob11 := by
  intro z
  have e := h (entry76Integral z) (entry76_good z)
  dsimp only at e
  rw [entry76_generic,entry76_special,entry76_points] at e
  rw [integralG₂_mod,integralG₃_mod]
  exact entry76_characteristic _ _ _ e

theorem entry76_trace (h : G.goodReductionTrace11) (z : ℤ_[11]) :
    (G.frobenius (elevenCurve z)).det = 11 ∧ (G.frobenius (elevenCurve z)).trace = -2 := by
  obtain ⟨hd,ht⟩ := G.frob11_of_goodReductionTrace h z
  rw [trace_reduction,Int.cast_neg,Int.cast_ofNat] at ht
  exact ⟨hd,ht⟩

#print axioms frob11_of_goodReductionTrace
#print axioms entry76_trace
end Q484.Katz.ModelData
