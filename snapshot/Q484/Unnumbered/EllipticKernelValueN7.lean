import Q484.Unnumbered.EllipticKernelPrimeN7

namespace Q484.Unnumbered
open Q484.Geometry Q484.Mixed MvPolynomial Matrix AlgebraicGeometry TopologicalSpace Filter Topology
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] {A : AbelianVariety K} {E : VectorExtension A}
    {chart : E.parameters (Fin 2)} {l : E.points →+ (Fin 2 → L)}

theorem elliptic_kernel_value (hc : E.goodParameters chart) (hl : E.normalizedLog p chart l) :
    ∃! c : (E.project (fieldSource K)).ker →+ K,
      ∀ Y : (E.project (fieldSource K)).ker, l Y.val 1 = algebraMap K L (c Y) := by
  have existsValue (Y : (E.project (fieldSource K)).ker) :
      ∃ b : K, l Y.val 1 = algebraMap K L b := by
    obtain ⟨b, hb⟩ := Q484.Rank.kernel_log E chart hc p hp.out.pos
      (local_norm p L).2.2.1 l hl Y.val Y.property
    exact ⟨b 1, congrFun hb 1⟩
  choose b hb using existsValue
  have inj := (algebraMap K L).injective
  let c : (E.project (fieldSource K)).ker →+ K :=
    { toFun := b
      map_zero' := by
        apply inj
        rw [← hb, map_zero]
        change l 0 1 = 0
        rw [map_zero]
        rfl
      map_add' := by
        intro x y
        apply inj
        rw [← hb, map_add, ← hb x, ← hb y]
        change l (x.val + y.val) 1 = _
        rw [map_add]
        rfl }
  refine ⟨c, hb, ?_⟩
  intro d hd
  apply AddMonoidHom.ext
  intro Y
  exact inj ((hd Y).symm.trans (hb Y))

theorem elliptic_kernel_prime_uniform (main : allPlacesMixedLogarithm)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (hu : E.universal) (hc : E.goodParameters chart) (hl : E.normalizedLog p chart l)
    (dim : topologicalKrullDim A.variety.left ≤ 1)
    {R : E.points} (hnt : ∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f)
    (D : A.parameters (Fin 1)) (hD : A.goodParameters D)
    (h : chart.U ≤ E.projection.left ⁻¹ᵁ D.U)
    (pull : chart.coord 0 = E.projection.left.appLE D.U chart.U h (D.coord 0)) :
    ∃ c : (E.project (fieldSource K)).ker →+ K,
      ∀ Y : (E.project (fieldSource K)).ker, l Y.val = ![0,algebraMap K L (c Y)] ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ p →
      let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
      RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y.val) 0,l (2 • R + Y.val) 1,(f a).toAdd] :
        MvPolynomial (Fin 5) K →ₐ[K] L) =
        Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C (c Y)} := by
  obtain ⟨c, hcval, _⟩ := elliptic_kernel_value hc hl
  refine ⟨c, ?_⟩
  intro Y
  have agree (b : K) (hb : l Y.val = ![0,algebraMap K L b]) : b = c Y :=
    (algebraMap K L).injective ((congrFun hb 1).symm.trans (hcval Y))
  have result (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) :=
    elliptic_kernel_prime_example main dense hu hc hl dim hnt hf ℓ hℓ hne D hD h pull
      Y.val Y.property
  constructor
  · obtain ⟨ℓ, hℓ, hlt⟩ := Nat.exists_infinite_primes (p + 1)
    obtain ⟨b, hb, _⟩ := result ℓ hlt (by omega)
    rw [← agree b hb]
    exact hb
  · intro ℓ hℓ hne
    obtain ⟨b, hb, eq⟩ := result ℓ hℓ hne
    rw [← agree b hb]
    exact eq

#print axioms elliptic_kernel_value
#print axioms elliptic_kernel_prime_uniform
end Q484.Unnumbered
