import Q484.Upper.NodeLocal

namespace Q484.HeightGrid
open NumberField Q484.Upper

variable {F T X : Type} [Field F] [NumberField F]

theorem cleared_scalar_nodeRing {d b : ℕ} {x : F}
    (hd : d ∣ b) (hx : ∃ k : 𝓞 F, (d : F) * x = algebraMap (𝓞 F) F k)
    (M : Ideal (𝓞 F)) : (b : F) * x ∈ nodeRing F M := by
  obtain ⟨n, rfl⟩ := hd
  obtain ⟨k, hk⟩ := hx
  rw [Nat.cast_mul, mul_comm (d : F), mul_assoc, hk]
  exact (nodeRing F M).mul_mem (by simpa using nodeRing_mem F M (n : 𝓞 F)) (nodeRing_mem F M k)

theorem grid_weights_nodeRing (w : T → ℕ → F) (c : T → Matrix X X F) (S : Finset ℕ)
    {dw dc b : ℕ} (hdw : dw ∣ b) (hdc : dc ∣ b)
    (hweight : ∀ t j, j ∈ S → ∃ k : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F k)
    (hconst : ∀ t i j, ∃ k : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F k)
    (M : Ideal (𝓞 F)) :
    (∀ t j, j ∈ S → (b : F) * w t j ∈ nodeRing F M) ∧
    (∀ t i j, (b : F) * c t i j ∈ nodeRing F M) :=
  ⟨fun t j hj => cleared_scalar_nodeRing hdw (hweight t j hj) M,
    fun t i j => cleared_scalar_nodeRing hdc (hconst t i j) M⟩

#print axioms grid_weights_nodeRing
end Q484.HeightGrid

