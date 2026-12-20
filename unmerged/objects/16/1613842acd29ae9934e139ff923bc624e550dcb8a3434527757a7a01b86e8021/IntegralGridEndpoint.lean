import Q484.HeightFull.IntegralGridWeights
import Q484.HeightFull.ChosenGridIntegral

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Upper NumberField

variable {I J X Y F : Type} [Field F] [NumberField F]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem integral_grid_endpoint (r : ℕ)
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {dout din b : ℕ}
    (hout : ∀ w i j, ∃ k : 𝓞 F, (dout : F) * out w i j = algebraMap (𝓞 F) F k)
    (hin : ∀ i j, ∃ k : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F k)
    (ho : dout ∣ b) (hi : din ∣ b) (m : Ideal (𝓞 F)) :
    (∀ i j, (b : F) * directionEndpoint r out i j ∈ nodeRing F m) ∧
    (∀ i j, (b : F) * input i j ∈ nodeRing F m) := by
  let S := nodeRing F m
  refine ⟨?_, fun i j => cleared_scalar_nodeRing hi (hin i j) m⟩
  have hd (a : Col I J) : direction I J F a ∈ S := by
    cases a <;> simp [direction, rawFrame, Matrix.one_apply] <;> split <;> simp
  intro i j
  rw [directionEndpoint, Matrix.sum_apply, Finset.mul_sum]
  apply S.sum_mem
  intro w _
  rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact S.mul_mem (S.prod_mem fun a _ => hd (w a)) (cleared_scalar_nodeRing ho (hout w i j) m)

#print axioms integral_grid_endpoint
end Q484.HeightGrid

