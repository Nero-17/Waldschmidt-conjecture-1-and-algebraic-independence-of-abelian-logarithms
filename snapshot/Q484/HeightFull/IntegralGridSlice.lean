import Q484.HeightFull.IntegralGridEndpoint
import Q484.HeightFull.IntegralGridSample

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Readout Q484.Tensor NumberField
variable {F X Y T W I J : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem integral_grid_slice (r : ℕ) (ops : T → Matrix X X F)
    (words : W → List T) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {dout din b n : ℕ} (q : F) (M : Ideal (𝓞 F))
    (hout : ∀ w i j, ∃ k : 𝓞 F, (dout : F) * out w i j = algebraMap (𝓞 F) F k)
    (hin : ∀ i j, ∃ k : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F k)
    (ho : dout ∣ b) (hi : din ∣ b) (hq : q ∈ nodeRing F M)
    (hop : ∀ t i j, q * ops t i j ∈ nodeRing F M)
    (hn : ∀ l, (words l).length ≤ n) (i : W × Y) (j : Y) :
    ((b : F) * (q ^ n * b)) * sliceMatrix ops words (directionEndpoint r out) input i j ∈
      nodeRing F M := by
  obtain ⟨he,hi'⟩ := integral_grid_endpoint r out input hout hin ho hi M
  let S := nodeRing F M
  have hw (v : List T) (k a : X) :
      q ^ v.length * (v.map ops).prod k a ∈ S := by
    induction v generalizing k with
    | nil =>
      simp only [List.length_nil, pow_zero, one_mul, List.map_nil, List.prod_nil, Matrix.one_apply]
      split <;> simp
    | cons t v ih =>
      rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.mul_sum]
      apply S.sum_mem
      intro l _
      rw [mul_mul_mul_comm]
      exact S.mul_mem (hop t k l) (ih l)
  have hm (k a : X) : q ^ n * ((words i.1).map ops).prod k a ∈ S := by
    have h := S.mul_mem (S.pow_mem hq (n - (words i.1).length)) (hw (words i.1) k a)
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn i.1)] at h
  rw [sliceMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  apply S.sum_mem
  intro k _
  rw [← mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  apply S.sum_mem
  intro l _
  have h := S.mul_mem (he i.2 k) (S.mul_mem (hm k l) (hi' l j))
  convert h using 1
  ring

#print axioms integral_grid_slice
end Q484.HeightGrid
