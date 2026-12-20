import Q484.SignedFull.DirectGridPolynomial
import Q484.SignedFull.DirectReceiveEndpoint

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open scoped Classical

theorem gridResidual {I J X Y V W Z F K : Type} [Field F] [CharZero F] [NormedField K]
    [IsUltrametricDist K] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (places : Finset V) (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) (σ : F →+* K) (x : MarkParam I J → K) (ops : Z → Matrix X X F)
    {B δ R height bits : ℝ} {n t : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hc : ‖σ z‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ a i j, localPair B δ (σ (ops a i j)) (eval x (MvPolynomial.map σ (poly v a i j))))
    (ho : ∀ b i j, ‖σ (out b i j)‖ ≤ B)
    (hleft : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B)
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B)
    (hsize : R*B^(n+2) ≤ (2:ℝ)^bits)
    (herr : R*(δ*B^(n+1)) ≤ (2:ℝ)^(-(height+(t:ℝ)*bits))) :
    let P := gridPolynomial places poly z words out input
    let A := z • sliceMatrix ops words (directionEndpoint r out) input
    (∀ l k b, ‖eval x (MvPolynomial.map σ (P v.val l k b))‖ ≤ (2:ℝ)^bits) ∧
    ∀ l k, ‖σ (A l k) - ∑ b, eval x (MvPolynomial.map σ (P v.val l k b)) *
      pureCoordinates (2*r) (direction I J K) b‖ ≤ (2:ℝ)^(-(height+(t:ℝ)*bits)) := by
  intro P A
  have ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖ := fun _ _ => IsUltrametricDist.norm_add_le_max _ _
  unfold P
  rw [gridPolynomial_at]
  constructor
  · intro l k b
    exact (right_receive σ ultra x (poly v) ops words (out b) input z hB hd hc hlen hop (ho b) hi l k).2.1.trans hsize
  · intro l k
    have h := (right_receive σ ultra x (poly v) ops words (directionEndpoint r out) input z
      hB hd hc hlen hop hleft hi l k).2.2.trans herr
    rw [slice_direction r (poly v) words out input z l k] at h
    have hdir : ∀ j, σ (direction I J F j) = direction I J K j := by
      intro j
      cases j <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite]
    simpa only [A,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,map_C,eval_C,
      pureCoordinates,map_prod,hdir] using h

#print axioms gridResidual
end Q484.Signed.Direct
