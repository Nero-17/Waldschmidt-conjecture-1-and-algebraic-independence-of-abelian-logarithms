import Q484.Mixed.SchemeRemond
namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} (T : Type)

theorem n14ActualCDLabels (R : A.points × Additive (T → Kˣ)) (c : ℕ)
    (uniform : ∀ N : ℕ, 0 < N → ∀ q : productPoints A T Ω,
      N • q = extendMarked A T R → ∀ t : productPoints A T Ω, N • t = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
        act A T σ q = q + c • t)
    (N : ℕ) (hN : 0 < N) (q : productPoints A T Ω)
    (hq : N • q = extendMarked A T R)
    {I : Type} (label : I → productPoints A T Ω) (hl : ∀ i, N • label i = 0)
    (t : productPoints A T Ω) (ht : N • t = 0) :
    ∃ σ : Ω ≃ₐ[K] Ω, act A T σ q = q + c • t ∧
      (∀ i, act A T σ (label i) = label i ∧
        act A T σ (q + label i) = (q + label i) + c • t ∧
        N • (q + label i) = extendMarked A T R) ∧
      (Nonempty T → ∀ ζ : Ωˣ, ζ ^ N = 1 → σ (ζ : Ω) = (ζ : Ω)) ∧
      (IsEmpty T → ∀ i, (label i).2 = 0) := by
  obtain ⟨σ,fixing,shift⟩ := uniform N hN q hq t ht
  refine ⟨σ,shift,?_,?_,?_⟩
  · intro i
    have fixed := fixing _ (hl i)
    refine ⟨fixed,?_,?_⟩
    · rw [map_add,shift,fixed,add_right_comm]
    · exact (nsmul_add q (label i) N).trans ((congrArg₂ (· + ·) hq (hl i)).trans (add_zero _))
  · rintro ⟨j⟩ ζ hζ
    let y : productPoints A T Ω := (0, Additive.ofMul (fun _ => ζ))
    have hy : N • y = 0 := by
      apply Prod.ext
      · change N • (0 : A.pointsOver Ω) = 0
        exact smul_zero _
      · apply Additive.toMul.injective
        change (fun _ : T => ζ) ^ N = 1
        funext i
        rw [Pi.pow_apply]
        exact hζ
    exact congrArg (fun z : productPoints A T Ω => (z.2.toMul j : Ω)) (fixing y hy)
  · intro empty i
    apply Additive.toMul.injective
    funext j
    exact (empty.false j).elim
end Q484.Mixed
