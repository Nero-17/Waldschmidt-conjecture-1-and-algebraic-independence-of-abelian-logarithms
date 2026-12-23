import Q484.Mixed.SchemeRemond

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {A : AbelianVariety K} (E : VectorExtension A) (T : Type)

/-- The multiplier in CD17 is fixed before any level or product division
point is chosen. The kernel is tested over K at the original marked point. -/
theorem n14ActualCDUniform (R : E.points × Additive (T → Kˣ))
    (cd : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T R c Ω)
    (kernel : ∀ f : ProductEnd A T, f.points K
      (A.extend K (E.project (fieldSource K) R.1), R.2) = 0 →
      ∀ t : productPoints A T Ω, f.points Ω t = 0) :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ q : productPoints A T Ω,
      N • q = extendMarked A T (E.project (fieldSource K) R.1, R.2) →
      ∀ t : productPoints A T Ω, N • t = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
        act A T σ q = q + c • t := by
  obtain ⟨c,hc,lower⟩ := cd
  exact ⟨c,hc,fun N hN q hq t ht =>
    lower N hN.ne' q hq t ht (fun f hf => kernel f hf t)⟩

theorem n14ActualCDUniformDense [Fintype T] [AlgebraicGeometry.IsIntegral A.variety.left]
    (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ =>
      (n • A.extend K (E.project (fieldSource K) R.1)).toMul.left (⊥ : PrimeSpectrum K)))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K) ^ z i) = 1 → z = 0)
    (cd : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T R c Ω) :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ q : productPoints A T Ω,
      N • q = extendMarked A T (E.project (fieldSource K) R.1, R.2) →
      ∀ t : productPoints A T Ω, N • t = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
        act A T σ q = q + c • t := by
  apply n14ActualCDUniform E T R cd
  intro f hf t
  rw [← f.blocks_eval]
  exact kernel_intersection _ R.2.toMul dense hind f.blocks ((f.blocks_eval K _).trans hf) t
end Q484.Mixed
