import Q484.MixedFull.JetConvolution

namespace Q484.Mixed
open scoped Classical

theorem chosen_jet_swap {d : ℕ} {R : Type} [CommSemiring R]
    (a b c : (Fin d → ℕ) → R) :
    jetConvolution (jetConvolution a b) c = jetConvolution (jetConvolution a c) b := by
  funext j
  have expand (f g : (Fin d → ℕ) → R) :
      jetConvolution (jetConvolution a f) g j =
        ∑ i ∈ Finset.Iic j, ∑ k ∈ Finset.Iic j,
          if k+i ≤ j then a (j-i-k) * f k * g i else 0 := by
    unfold jetConvolution
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have he : Finset.Iic (j-i) = (Finset.Iic j).filter (fun k => k+i ≤ j) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_filter]
      constructor
      · intro hk
        constructor
        · exact fun t => (hk t).trans (Nat.sub_le _ _)
        · intro t
          have h : i t ≤ j t := Finset.mem_Iic.mp hi t
          have ht : k t ≤ j t - i t := hk t
          change k t + i t ≤ j t
          omega
      · intro hk t
        have ht : k t + i t ≤ j t := hk.2 t
        change k t ≤ j t - i t
        omega
    rw [he]
  rw [expand b c, expand c b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  have hs : j-i-k = j-k-i := by
    funext t
    change j t - i t - k t = j t - k t - i t
    omega
  rw [hs, add_comm k i, mul_right_comm]

#print axioms chosen_jet_swap
end Q484.Mixed
