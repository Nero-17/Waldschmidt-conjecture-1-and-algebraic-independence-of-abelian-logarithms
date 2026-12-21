import Q484.Rank.D11SeparatorUse23
import Q484.Geometry.Galois

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem d11_chart_coords23 (P : AbelianVariety ℚ) (R : CommRingCat.{0})
    (u : Spec R ⟶ P.variety.left) [Mono u] {I : Type*} (r : I → R) :
    ∃ c : P.pointsOver Ω → I → Ω,
      (∀ x : P.pointsOver Ω, ∀ f : R ⟶ CommRingCat.of Ω,
        Spec.map f ≫ u = x.toMul.left → ∀ i, c x i = f (r i)) ∧
      (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ x, c (σ • x) = σ ∘ c x) := by
  let D (x : P.pointsOver Ω) := ∃ f : R ⟶ CommRingCat.of Ω,
    Spec.map f ≫ u = x.toMul.left
  let c (x : P.pointsOver Ω) (i : I) : Ω :=
    if h : D x then h.choose (r i) else 0
  have readout (x : P.pointsOver Ω) (f : R ⟶ CommRingCat.of Ω)
      (hf : Spec.map f ≫ u = x.toMul.left) (i : I) : c x i = f (r i) := by
    have h : D x := ⟨f,hf⟩
    have he : h.choose = f := Spec.map_injective
      ((cancel_mono u).mp (h.choose_spec.trans hf.symm))
    simp only [c, dif_pos h, he]
  have liftChart (σ : Ω ≃ₐ[ℚ] Ω) (x : P.pointsOver Ω)
      (f : R ⟶ CommRingCat.of Ω) (hf : Spec.map f ≫ u = x.toMul.left) :
      Spec.map (f ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ u =
        (σ • x).toMul.left := by
    rw [Spec.map_comp, Category.assoc, hf]
    rfl
  refine ⟨c, readout, ?_⟩
  intro σ x
  funext i
  by_cases hx : D x
  · obtain ⟨f,hf⟩ := hx
    rw [Function.comp_apply, readout x f hf i, readout _ _ (liftChart σ x f hf) i]
    rfl
  · have hn : ¬ D (σ • x) := by
      rintro ⟨f,hf⟩
      have h : D (σ⁻¹ • (σ • x)) := ⟨_,liftChart σ⁻¹ _ f hf⟩
      rw [inv_smul_smul] at h
      exact hx h
    simp only [Function.comp_apply, c, dif_neg hx, dif_neg hn, map_zero]

#print axioms d11_chart_coords23
end Q484.Rank
