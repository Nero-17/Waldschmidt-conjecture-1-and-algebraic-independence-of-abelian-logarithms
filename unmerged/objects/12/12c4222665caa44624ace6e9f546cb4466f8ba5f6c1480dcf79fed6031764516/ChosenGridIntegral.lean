import Q484.SignedFull.RightSlice
import Q484.Upper.NodeLocal
namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Tensor NumberField
variable {I J X Y F Z W U D : Type} [Field F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosen_word_mem (S : Subring F) (ops : Z → Matrix X X F)
    (h : ∀ l i j, ops l i j ∈ S) (w : List Z) (i j : X) :
    (w.map ops).prod i j ∈ S := by
  induction w generalizing i with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply]
    split <;> simp
  | cons l w ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact S.sum_mem fun k _ => S.mul_mem (h l i k) (ih k)

theorem chosen_sample_mem (S : Subring F) (letters : U → Matrix X X F)
    (s : Finset D) (coeff : Z → D → F) (digits : Z → D → List U) (corr : Z → Matrix X X F)
    (h : ∀ l i j, letters l i j ∈ S) (hc : ∀ l a, a ∈ s → coeff l a ∈ S)
    (hr : ∀ l i j, corr l i j ∈ S) (l : Z) (i j : X) :
    ((∑ a ∈ s, coeff l a • ((digits l a).map letters).prod) + corr l) i j ∈ S := by
  rw [Matrix.add_apply,Matrix.sum_apply]
  exact S.add_mem (S.sum_mem fun a ha => S.mul_mem (hc l a ha)
    (chosen_word_mem S letters h (digits l a) i j)) (hr l i j)

theorem chosen_grid_integral [NumberField F] (r : ℕ)
    (m : Ideal (𝓞 F)) (z : F) (ops : Z → Matrix X X F) (words : W → List Z)
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (ho : ∀ w i j, z * out w i j ∈ Q484.Upper.nodeRing F m)
    (hi : ∀ i j, input i j ∈ Q484.Upper.nodeRing F m)
    (hp : ∀ l i j, ops l i j ∈ Q484.Upper.nodeRing F m)
    (i : W × Y) (j : Y) :
    (z • sliceMatrix ops words (directionEndpoint r out) input) i j ∈ Q484.Upper.nodeRing F m := by
  let S := Q484.Upper.nodeRing F m
  have hd (a : Col I J) : direction I J F a ∈ S := by
    cases a <;> simp [direction,rawFrame,Matrix.one_apply] <;> split <;> simp
  have he (k : X) : z * directionEndpoint r out i.2 k ∈ S := by
    rw [directionEndpoint,Matrix.sum_apply,Finset.mul_sum]
    apply S.sum_mem
    intro w _
    rw [Matrix.smul_apply,smul_eq_mul,mul_left_comm]
    exact S.mul_mem (S.prod_mem fun a _ => hd (w a)) (ho w i.2 k)
  rw [Matrix.smul_apply,smul_eq_mul,sliceMatrix,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
  apply S.sum_mem
  intro k _
  rw [← mul_assoc,Matrix.mul_apply]
  exact S.mul_mem (he k) (S.sum_mem fun a _ => S.mul_mem
    (chosen_word_mem S ops hp (words i.1) k a) (hi a j))
#print axioms chosen_grid_integral
end Q484.HeightGrid
