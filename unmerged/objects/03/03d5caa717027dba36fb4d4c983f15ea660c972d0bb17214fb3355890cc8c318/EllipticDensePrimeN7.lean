import Q484.Unnumbered.EllipticPrimeN7
import Q484.Geometry.OrbitDense
import Q484.Curve.StollSectionUnit
import Q484.Curve.StollIrreducible
import Q484.Rank.BaseReduced

namespace Q484.Unnumbered
open Q484.Geometry Q484.Mixed MvPolynomial Matrix AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [CharZero K]

theorem elliptic_nontorsion_dense [IsAlgClosed K] (A : AbelianVariety K)
    (dim : topologicalKrullDim A.variety.left ≤ 1)
    (P : A.points) (hnt : ∀ n : ℤ, n • P = 0 → n = 0) : A.cyclicDense P := by
  letI := Q484.Curve.stoll_variety_irreducible A
  letI : AlgebraicGeometry.IsReduced A.variety.left := Q484.Rank.reduced_smooth_scheme A.variety.hom
  letI : AlgebraicGeometry.IsIntegral A.variety.left := isIntegral_of_irreducibleSpace_of_isReduced _
  apply (A.cyclicDense_iff_denseRange P).mpr
  intro z
  apply mem_closure_iff.mpr
  intro U hU hz
  let V : A.variety.left.Opens := ⟨U,hU⟩
  letI : Nonempty V := ⟨⟨z,hz⟩⟩
  have hf := Q484.Curve.stoll_open_cofinite A.variety dim V
  have hi : Function.Injective (fun n : ℤ => (n • P).toMul) := by
    intro i j hij
    apply sub_eq_zero.mp
    apply hnt
    rw [sub_smul, sub_eq_zero]
    exact Additive.toMul.injective hij
  by_contra h
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨n,rfl⟩ hn
  exact h ⟨_,hn,n,rfl⟩

theorem elliptic_dense_prime_example (main : allPlacesMixedLogarithm)
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    {chart : E.parameters (Fin 2)} (hc : E.goodParameters chart)
    {l : E.points →+ (Fin 2 → L)} (hl : E.normalizedLog p chart l)
    (dim : topologicalKrullDim A.variety.left ≤ 1)
    {R : E.points} (hnt : ∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) (c : K) :
    let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
    RingHom.ker (aeval ![l R 0,l R 1,2*l R 0,2*l R 1 + algebraMap K L c,(f a).toAdd] :
      MvPolynomial (Fin 5) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  exact elliptic_prime_example main dense hu hc hl
    (elliptic_nontorsion_dense A dim (E.project (fieldSource K) R) hnt) hf ℓ hℓ hne c

#print axioms elliptic_dense_prime_example
end Q484.Unnumbered
