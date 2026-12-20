import Q484.HeightFull.MarkedVectorSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {K F I : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K)
    (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2) ≤ V)
    (b₀ : Γ(E.total.left,V)) (σ : F →ₐ[K] ℂ)

include hV in
theorem vectorGridDescent {J : I → Type} (a : Values (F := F) J)
    (Y : I → E.ambientPoints F) (X B : I → ℂ)
    (chart : ∀ t, (E.project _ (changePoint E σ (Y t))).toMul.left
      (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coord : ∀ t, pivotRatios e 2 (E.project _ (changePoint E σ (Y t))) (chart t) 0 = X t)
    (val : ∀ t, ambientEval V (changePoint E σ (Y t)).toMul (hV (chart t)) b₀ = B t)
    (hx : ∀ t, σ (a.W t) = X t) (hb : ∀ t, σ (a.B t) = B t) :
    ∃ hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
    (∀ t, a.B t = ambientEval V (Y t).toMul (hV (hy t)) b₀) ∧
    ∀ t, pivotRatios e 2 (E.project _ (Y t)) (hy t) 0 = a.W t := by
  have eq (t) : E.project _ (changePoint E σ (Y t)) =
      Additive.ofMul (changeArrow σ ≫ (E.project _ (Y t)).toMul) := by
    apply Additive.toMul.injective
    exact Category.assoc (changeArrow σ) (Y t).toMul E.projection
  have ch (t) : (changeArrow σ ≫ (E.project _ (Y t)).toMul).left
      (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 := by
    have h := chart t
    rw [eq t] at h
    exact h
  let hy := fun t => (change_mem σ _ (E.project _ (Y t)).toMul).mp (ch t)
  have inj : Function.Injective σ := σ.injective
  refine ⟨hy,?_,?_⟩
  · intro t
    apply inj
    rw [hb,change_eval σ V (Y t).toMul _ (hV (chart t))]
    exact (val t).symm
  · intro t
    apply inj
    unfold pivotRatios
    rw [hx,change_eval σ _ (E.project _ (Y t)).toMul _ (ch t)]
    have h := coord t
    have other : ∀ (y : A.pointsOver ℂ) (_ : y = Additive.ofMul (changeArrow σ ≫ (E.project _ (Y t)).toMul)) (h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2), pivotRatios e 2 y h 0 = X t → pivotRatios e 2 (Additive.ofMul (changeArrow σ ≫ (E.project _ (Y t)).toMul)) (ch t) 0 = X t := by intro y e; subst y; exact fun _ a => a
    exact other _ (eq t) _ h

#print axioms vectorGridDescent
end Q484.HeightFull


