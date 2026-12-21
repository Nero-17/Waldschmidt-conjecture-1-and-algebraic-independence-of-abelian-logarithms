import JActualTower1512Rows
namespace Q484.Curve
universe u
theorem tower1512Order {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K]
    (r a : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (deficient : ∃ i, r i < a i)
    (pull : ∀ i, (Fin (a i) → F) →ₗ[F] K)
    (inj : ∀ i, r i < a i → Function.Injective (pull i))
    {E : Type*} [AddCommGroup E] [Module L E]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (R : ∀ j, E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun i => M j i))
    (s u v : L) (hs : s ≠ 0) (hu : u ≠ 0)
    (h0 : ∀ j p, R j (differentialCoeffs c 0) p =
      s * algebraMap K L (pull j (Pi.single p 1)))
    (h1 : ∀ j p, R j (differentialCoeffs c 1) p =
      u * algebraMap K L (D (pull j (Pi.single p 1))) +
      v * algebraMap K L (pull j (Pi.single p 1))) :
    ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2 := by
  by_cases hfirst : c 1 ∈ V
  · right
    apply annihilator_ideal_order
    rw [annihilator_order_iff]
    constructor
    · intro i hi
      interval_cases i
      · exact hzero
      · exact hfirst
    · intro hsecond
      exact tower1512Rows r a e M h hk D t ht deficient pull inj V c R hR s u v hs hu h0 h1
        (by simpa [differentialCoeffs] using hfirst)
        (by simpa [differentialCoeffs, two_nsmul] using V.add_mem hsecond hsecond)
  · left
    apply annihilator_ideal_order
    rw [annihilator_order_iff]
    exact ⟨fun i hi => by rwa [show i = 0 by omega], hfirst⟩

#print axioms tower1512Order
end Q484.Curve
