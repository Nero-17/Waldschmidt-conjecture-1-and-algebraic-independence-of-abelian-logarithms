import JMHeightClosed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q484.Height.SegreChart
variable {I J : Type} [DecidableEq I] [DecidableEq J]
    (K : Type) [Field K]
    {X Y : Scheme.{0}} (f : X ⟶ Y) (𝒰 : Y.OpenCover)
    (a : 𝒰.I₀ → I) (b : 𝒰.I₀ → J)
    (e : ∀ i, pullback f (𝒰.f i) ≅
      Spec (.of (MvPolynomial ({x : I // x ≠ a i} ⊕ {y : J // y ≠ b i}) K)))
    (d : ∀ i, 𝒰.X i ≅ Spec (.of (MvPolynomial {p : I × J // p ≠ (a i, b i)} K)))
    (h : ∀ i, pullback.snd f (𝒰.f i) ≫ (d i).hom =
      (e i).hom ≫ chartSpec K (a i) (b i))
include h in
theorem closed_restriction_of_chartSpec (i : 𝒰.I₀) :
    IsClosedImmersion (pullback.snd f (𝒰.f i)) := by
  have he : pullback.snd f (𝒰.f i) =
      (e i).hom ≫ chartSpec K (a i) (b i) ≫ (d i).inv := by
    rw [← Category.assoc, ← h i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  infer_instance
include h in
theorem closed_of_chartSpec : IsClosedImmersion f := by
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro i
  exact closed_restriction_of_chartSpec K f 𝒰 a b e d h i
include h in
theorem closed_comp_chartSpec {W : Scheme.{0}}
    (g : W ⟶ X) [IsClosedImmersion g] :
    IsClosedImmersion (g ≫ f) := by
  letI := closed_of_chartSpec K f 𝒰 a b e d h
  infer_instance
end Q484.Height.SegreChart
