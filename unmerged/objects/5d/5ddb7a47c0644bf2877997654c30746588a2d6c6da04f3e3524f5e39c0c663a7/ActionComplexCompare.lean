import Q484.Height.ComplexEmbedding
import Q484.HeightFull.VectorOpenPoint

namespace Q484.HeightFull
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ] [Algebra K ℂ]
    [DecidableEq L] {C : AbelianVariety K}

theorem actionComplexCompare (W : WeierstrassCurve.Affine K)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    {sigma : ℂ → ℂ} (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (ψ : Point ((W.baseChange L).baseChange ℂ) ≃+ C.pointsOver ℂ) :
    let proj := ψ.toAddMonoidHom.comp exp
    let baseMap := ψ.toAddMonoidHom.comp (complexPointEmbedding W L)
    (∀ a, proj (log a) = baseMap a) ∧ Function.Injective baseMap ∧
      (∀ z, sigma z = 0 ↔ proj z = 0) ∧ (∀ a, proj (Λ a) = 0) := by
  refine ⟨fun a => congrArg ψ (law a), ψ.injective.comp (complexPointEmbedding_injective W L),
    fun z => (zeroes z).trans (map_eq_zero_iff ψ ψ.injective).symm, ?_⟩
  intro a
  exact (map_eq_zero_iff ψ ψ.injective).mpr ((exactness _).mpr ⟨a,rfl⟩)

#print axioms actionComplexCompare
end Q484.HeightFull

