import Q484.SignedFull.DirectGridPolynomial
import Q484.SignedFull.ClearSlice
import Q484.SignedFull.RightSliceBounds

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Tensor Q484.Crystal Q484.Readout MvPolynomial NumberField
open scoped Classical
variable {X Y F V I J W Z : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]

theorem gridPolynomial_cost (places : Finset V)
    (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) {r : ℕ} (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {n d jetDegree base N degree dc dout dop din ec eo ep ei : ℕ}
    (hlen : ∀ w, (words w).length ≤ n)
    (hdeg : ∀ v t i j, (poly v t i j).totalDegree ≤ d)
    (hjet : n*d ≤ jetDegree)
    (hop : ∀ v t i j, clearsGrid dop (poly v t i j))
    (ho : ∀ b i j, ∃ a : 𝓞 F, (dout : F) * out b i j = algebraMap (𝓞 F) F a)
    (hi : ∀ i j, ∃ a : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F a)
    (hc : ∃ a : 𝓞 F, (dc : F) * z = algebraMap (𝓞 F) F a)
    (hc' : dc ∣ (base*N)^ec) (ho' : dout ∣ (base*N)^eo)
    (hp' : dop ∣ (base*N)^ep) (hi' : din ∣ (base*N)^ei)
    (budget : ec + (eo + (ep*n + ei)) ≤ degree + jetDegree) :
    let P := gridPolynomial places poly z words out input
    (∀ v ∈ places, ∀ i j w, (P v i j w).totalDegree ≤ jetDegree) ∧
    (∀ v ∈ places, ∀ i j w, clearsGrid (base^(degree+jetDegree)*N^(degree+jetDegree)) (P v i j w)) := by
  intro P
  constructor
  · intro v hv i j w
    let a : ↥places := ⟨v,hv⟩
    change (gridPolynomial places poly z words out input a.val i j w).totalDegree ≤ _
    rw [gridPolynomial_at]
    exact (right_slice_degree (poly a) words out input z (hdeg a) hlen w i j).trans hjet
  · intro v hv i j w
    let a : ↥places := ⟨v,hv⟩
    change clearsGrid _ (gridPolynomial places poly z words out input a.val i j w)
    rw [gridPolynomial_at, ← mul_pow]
    exact (clearsGrid.slice (hop a) (ho w) hi hc hlen i j).dvd
      ((sliceDenom_dvd hc' ho' hp' hi' n).trans (pow_dvd_pow _ budget))

#print axioms gridPolynomial_cost
end Q484.Signed.Direct
