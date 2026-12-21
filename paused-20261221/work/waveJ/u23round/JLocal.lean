import Mathlib

namespace Q484.U23Round

variable {R J I : Type*} [CommRing R]

-- S indexes samples at v and U indexes all other samples.
theorem selectedPlaceDecomposition (S : Finset J) (U : Finset I)
    (ξ T : R) (c l A : J → R) (b B : I → R) :
    ξ * T - ((∑ j ∈ S, l j * A j) + ∑ i ∈ U, b i * B i) =
      ξ * (T - ∑ j ∈ S, c j * A j) +
      (∑ j ∈ S, (ξ * c j - l j) * A j) - ∑ i ∈ U, b i * B i := by
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
  ring

-- For H = 2^q O_v at p = 2, herr uses 3q ≤ 2P,
-- eventually true from q = o(P), with |2|_v = 1/2.
theorem selectedPlaceMem (H : AddSubgroup R) (S : Finset J) (U : Finset I)
    (ξ T : R) (c l A : J → R) (b B : I → R)
    (herr : ξ * (T - ∑ j ∈ S, c j * A j) ∈ H)
    (hnear : ∀ j ∈ S, (ξ * c j - l j) * A j ∈ H)
    (haway : ∀ i ∈ U, b i * B i ∈ H) :
    ξ * T - ((∑ j ∈ S, l j * A j) + ∑ i ∈ U, b i * B i) ∈ H := by
  rw [selectedPlaceDecomposition S U ξ T c l A b B]
  exact H.sub_mem (H.add_mem herr (H.sum_mem hnear)) (H.sum_mem haway)

end Q484.U23Round
