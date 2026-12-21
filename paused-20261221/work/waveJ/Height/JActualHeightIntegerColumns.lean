import JActualHeightProjectedRegulator
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime]

theorem actualIntegerApproximation (x : ℤ_[p]) (n : ℕ) :
    ∃ z : ℤ, ∃ t : ℤ_[p], (z : ℤ_[p]) - x = (p : ℤ_[p]) ^ n * t := by
  let f : ℤ_[p] →+* ZMod (p ^ n) := PadicInt.toZModPow n
  let z : ℤ := ((f x).val : ℤ)
  have hz : f (z : ℤ_[p]) = f x := by
    rw [map_intCast]
    simp [z, ZMod.natCast_zmod_val]
  have hk : (z : ℤ_[p]) - x ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, hz, sub_self]
  refine ⟨z, ?_⟩
  unfold f at hk
  rw [PadicInt.ker_toZModPow] at hk
  try rw [Ideal.span_singleton_pow] at hk
  exact Ideal.mem_span_singleton.mp hk

theorem actualIntegerColumns {I : Type}
    (N : Submodule ℤ_[p] (I → ℤ_[p])) (a : ℕ) (b : Module.Basis I ℤ_[p] N) :
    ∃ B : Matrix I I ℤ, ∀ i, ∃ z : I → ℤ_[p],
      (fun j => (B j i : ℤ_[p])) - (b i : I → ℤ_[p]) = (p : ℤ_[p]) ^ (a + 1) • z := by
  choose B T h using fun i j => actualIntegerApproximation ((b i : I → ℤ_[p]) j) (a+1)
  refine ⟨Matrix.of (fun j i => B i j), fun i => ⟨T i, ?_⟩⟩
  funext j
  exact h i j
end Q484.Height
