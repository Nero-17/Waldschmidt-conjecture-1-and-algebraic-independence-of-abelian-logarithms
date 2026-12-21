import Q484.Unnumbered.EllipticActualPrimeN7
import Q484.Rank.ComplexPadic
import Q484.Rank.JointExplicitAll
import Q484.Local.SmoothDimension

namespace Q484.Unnumbered
open Q484.Geometry Q484.Mixed Q484.Rank MvPolynomial Matrix AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 1600000 in
theorem elliptic_prime_cp_example (main : allPlacesMixedLogarithm)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (emb : K →+* PadicComplex p)
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    (degree : BostDimension A)
    (dim : Module.finrank K (lieSpace A.variety A.origin) = 1) :
    letI := emb.toAlgebra
    ∃ f : Kˣ →* Multiplicative (PadicComplex p),
      NormalizedLog p (algebraMap K (PadicComplex p)) f ∧
      (∀ g, NormalizedLog p (algebraMap K (PadicComplex p)) g → g = f) ∧
      ∃ (chart : E.parameters (Fin 2)) (l : E.points →+ (Fin 2 → PadicComplex p)),
        E.goodParameters chart ∧ E.normalizedLog p chart l ∧
        ∀ R : E.points, (∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0) →
        ∀ Y : E.points, E.project (fieldSource K) Y = 0 →
        ∃ c : K, l Y = ![0,algebraMap K (PadicComplex p) c] ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ p →
        let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
        RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y) 0,l (2 • R + Y) 1,(f a).toAdd] :
          MvPolynomial (Fin 5) K →ₐ[K] PadicComplex p) =
          Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  letI := emb.toAlgebra
  have topdim : topologicalKrullDim A.variety.left ≤ 1 := by
    simpa only [dim, Nat.cast_one] using Q484.Local.smoothDimension A
  letI : IsUltrametricDist (PadicComplex p) := (local_norm p (PadicComplex p)).1
  obtain ⟨f,hf,uniq⟩ := normalized_log_exists_unique
    (local_norm p (PadicComplex p)).2.2.1 (algebraMap K (PadicComplex p))
  obtain ⟨chart,l,hc,hl,h⟩ := elliptic_actual_prime_example main
    (complexPadic_dense p) hu degree dim topdim
  refine ⟨f,hf,uniq,chart,l,hc,hl,?_⟩
  intro R hr Y hy
  obtain ⟨c,hc',all⟩ := h R hr Y hy
  exact ⟨c,hc',all f hf⟩

#print axioms elliptic_prime_cp_example
end Q484.Unnumbered
