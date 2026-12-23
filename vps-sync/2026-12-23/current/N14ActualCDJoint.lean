import N14ActualKernelCD
import N14ActualCDUniform
import N14ActualCDLabels
namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

theorem n14ActualCDJoint {K T : Type} [Field K] [Fintype T]
    {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]
    (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (M : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) M.1).toMul))
    (u : Kˣ) (a : T → Kˣ) (v : T → ℤ) (e k : ℕ) (hk : 0 < k)
    (hv : ∀ i, u ^ v i ∈ Subgroup.zpowers u)
    (hind : ∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈
      (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0)
    (units : M.2.toMul = fun i => (a i ^ e / u ^ v i) ^ k)
    (r : ℕ) (hr : 0 < r) {Ω : Type} [Field Ω] [Algebra K Ω]
    (cd : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T (r • M.1, r • M.2) c Ω) :
    ∃ c : ℕ, 0 < c ∧
      (∀ N : ℕ, 0 < N → ∀ q : productPoints A T Ω,
        N • q = extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2) →
        ∀ t : productPoints A T Ω, N • t = 0 →
        ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
          act A T σ q = q + c • t) ∧
      ∀ (N : ℕ), 0 < N → ∀ q : productPoints A T Ω,
        N • q = extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2) →
        ∀ (I : Type) (label : I → productPoints A T Ω), (∀ i, N • label i = 0) →
        ∀ t : productPoints A T Ω, N • t = 0 →
    ∃ σ : Ω ≃ₐ[K] Ω, act A T σ q = q + c • t ∧
      (∀ i, act A T σ (label i) = label i ∧
        act A T σ (q + label i) = (q + label i) + c • t ∧
        N • (q + label i) = extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2)) ∧
      (Nonempty T → ∀ ζ : Ωˣ, ζ ^ N = 1 → σ (ζ : Ω) = (ζ : Ω)) ∧
      (IsEmpty T → ∀ i, (label i).2 = 0) := by
  obtain ⟨c,hc,uniform⟩ := n14ActualCDUniform E T (r • M.1, r • M.2) cd
    (fun f hf t => n14ActualKernelCD E milne M dense u a v e k hk hv hind units r hr t f hf)
  refine ⟨c,hc,uniform,?_⟩
  intro N hN q hq I label hl t ht
  exact n14ActualCDLabels T (E.project (fieldSource K) (r • M.1), r • M.2)
    c uniform N hN q hq label hl t ht

#print axioms n14ActualCDJoint
end Q484.Mixed
