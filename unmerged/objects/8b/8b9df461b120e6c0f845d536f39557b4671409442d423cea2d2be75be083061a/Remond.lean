import Q484.Mixed25.Group
import Q484.Mixed.Remond

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K}
  (E : VectorExtension A) (T : Type)

/-- CD Theorem 17, lower inclusion, expressed with actual endomorphisms
of the product scheme defined over the ground field. -/
def AffineRemond25 (R : E.points × Additive (T → Kˣ)) (c : ℕ)
    (Ω : Type) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ (N : ℕ), N ≠ 0 → ∀ q : productPoints A T Ω,
    N • q = extendMarked A T (E.project (fieldSource K) R.1, R.2) →
    ∀ t : productPoints A T Ω, N • t = 0 →
    (∀ u : productScheme A T ⟶ productScheme A T, affineGroupEnd u →
      productSchemePoints A T K (A.extend K (E.project (fieldSource K) R.1), R.2) ≫ u =
        productSchemePoints A T K 0 →
      productSchemePoints A T Ω t ≫ u = productSchemePoints A T Ω 0) →
    ∃ σ : Ω ≃ₐ[K] Ω,
      (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
      act A T σ q = q + c • t

theorem scheme_of_affine25 {R : E.points × Additive (T → Kˣ)} {c : ℕ}
    {Ω : Type} [Field Ω] [Algebra K Ω] (cd : AffineRemond25 E T R c Ω) :
    SchemeRemond E T R c Ω := by
  intro N hN q hq t ht h
  exact cd N hN q hq t ht (affineGroupEnd_kernel _ _ h)

open Q484.Readout
variable {L : Type} [Field L] [Algebra K L] [Fintype T]
theorem remond_full_affine25 [AlgebraicGeometry.IsIntegral A.variety.left]
    {N c : ℕ} [NeZero N] (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ =>
      (n • A.extend K (E.project (fieldSource K) R.1)).toMul.left (⊥ : PrimeSpectrum K)))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K) ^ z i) = 1 → z = 0)
    (cd : AffineRemond25 E T R c L)
    (Q : vectorPoints E T L) (hQ : N • Q = vectorMarked E T R) :
    ∀ t : productPoints A T L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A T L, N • y = 0 → act A T σ y = y) ∧
      act A T σ (vectorProject E T Q) = vectorProject E T Q + c • t := by
  exact remond_full E T R dense hind (remond_of_scheme E T (scheme_of_affine25 E T cd)) Q hQ

#print axioms remond_full_affine25
end Q484.Mixed
