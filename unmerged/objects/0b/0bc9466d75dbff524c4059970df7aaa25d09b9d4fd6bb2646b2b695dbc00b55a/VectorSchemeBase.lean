import Q484.HeightFull.VectorGridDescent
import Q484.HeightFull.VectorLocalScaled
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K F I : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K)
set_option quotPrecheck false
local notation "V" => (E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2))
theorem vectorSchemeBase (b₀ : Γ(E.total.left,V)) (σ : F →ₐ[K] ℂ)
    (P : I → E.ambientPoints F) (z t : I → ℂ) (ζ : ℂ → ℂ)
    (l : ℂ →+ A.pointsOver ℂ) (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    (read : ∀ a w, l a ≠ 0 →
      ∃ hy : (E.project _ (expV (a,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (a,w)).toMul hy b₀ = w - ζ a)
    (lift : ∀ i, expV (z i,t i) = changePoint E σ (P i))
    (nz : ∀ i, l (z i) ≠ 0)
    {B : Type} (u : ℂ → B) (sectionV : B → E.ambientPoints ℂ)
    (inc : ℂ →+ E.ambientPoints ℂ)
    (chart : ∀ a w, l a ≠ 0 → expV (a,w + ζ a) = sectionV (u a) + inc w)
    (basePt : I → B) (proj : ∀ i, u (z i) = basePt i) :
    ∃ (b : I → F) (hy : ∀ i, (E.project _ (P i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
      (∀ i, b i = ambientEval V (P i).toMul (hy i) b₀) ∧
      (∀ i, σ (b i) = t i - ζ (z i)) ∧
      ∀ i, changePoint E σ (P i) = sectionV (basePt i) + inc (σ (b i)) := by
  have eval (i : I) := read (z i) (t i) (nz i)
  simp only [lift] at eval
  choose hm eq using eval
  have hy (i : I) := (change_mem σ V (P i).toMul).mp (hm i)
  let b (i : I) := ambientEval V (P i).toMul (hy i) b₀
  have base (i : I) : σ (b i) = t i - ζ (z i) :=
    (change_eval σ V (P i).toMul (hy i) (hm i) b₀).trans (eq i)
  refine ⟨b,hy,fun _ => rfl,base,?_⟩
  intro i
  have h := chart (z i) (t i - ζ (z i)) (nz i)
  rw [sub_add_cancel,lift,proj,← base] at h
  exact h
#print axioms vectorSchemeBase
end Q484.HeightFull

