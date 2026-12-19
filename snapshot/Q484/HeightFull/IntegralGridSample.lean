import Q484.HeightFull.IntegralGridRaw
import Q484.HeightFull.IntegralGridWeights

namespace Q484.HeightGrid
open Q484.Upper Q484.Smooth NumberField

variable {F X T U : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]

theorem integral_grid_sample (raw : U → Matrix X X F)
    (digits : T → ℤ → List U) (u : T → ℕ → ℤ)
    (w : T → ℕ → F) (c : T → Matrix X X F) (S : Finset ℕ)
    {D : Ideal (𝓞 F)} {d : 𝓞 F} {p dw dc b : ℕ}
    (hd : d ∈ D) (hraw : ∀ q i j, IdealClears D (raw q i j))
    (hp : ∀ t z, (digits t z).length ≤ p)
    (hdw : dw ∣ b) (hdc : dc ∣ b)
    (hw : ∀ t j, j ∈ S → ∃ k : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F k)
    (hc : ∀ t i j, ∃ k : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F k)
    (M : Ideal (𝓞 F)) (t : T) (i j : X) :
    ((b : F) * algebraMap (𝓞 F) F d ^ p) *
      ((∑ k ∈ S, w t k • ((digits t (u t k)).map raw).prod) + c t) i j ∈ nodeRing F M := by
  obtain ⟨hweight,hcorr⟩ := grid_weights_nodeRing w c S hdw hdc hw hc M
  have hword := (raw_grid_multiplier raw hraw hd M).2
  rw [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum]
  apply (nodeRing F M).add_mem
  · apply (nodeRing F M).sum_mem
    intro k hk
    rw [Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]
    exact (nodeRing F M).mul_mem (hweight t k hk) (hword p _ (hp t (u t k)) i j)
  · rw [mul_comm (b : F), mul_assoc]
    exact (nodeRing F M).mul_mem ((nodeRing F M).pow_mem (nodeRing_mem F M d) p) (hcorr t i j)

#print axioms integral_grid_sample
end Q484.HeightGrid
