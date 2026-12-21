import JAANSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jabNormalizedQuotient {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (f : D.total.left ⟶ E.total.left) (h : W ≤ f ⁻¹ᵁ V)
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (restriction : IsPullback (f.resLE V W h) W.ι V.ι f) 
    (U : E.total.left.Opens) (Z : D.total.left.Opens)
    (u : U ≤ V) (z : Z ≤ W) (e : Z ≤ f ⁻¹ᵁ U)
    {L : Type} [NormedField L] (p : Spec (CommRingCat.of L) ⟶ D.total.left)
    (hp : ⊤ ≤ p ⁻¹ᵁ Z) (a X₀ : Γ(E.total.left, V)) (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (C : ℝ) :
    let left := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (p.appLE Z ⊤ hp (D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h s)))
    let right := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (p.appLE Z ⊤ hp (f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op s)))
    δ ≤ ‖left X₀‖ → ‖left a‖ ≤ C →
      ‖left a / left (X₀ ^ n)‖ ≤ C / δ ^ n ∧
      ‖right a / right (X₀ ^ n)‖ ≤ C / δ ^ n := by
  intro left right hx ha
  obtain ⟨hl, _, _, _, he⟩ :=
    jaaNormalizedFraction E D V W hv hw X gen f h base restriction U Z u z e p hp a X₀ n δ hδ hx
  have bound : ‖left a / left (X₀ ^ n)‖ ≤ C / δ ^ n := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right ha (norm_nonneg _)).trans (div_le_div_of_nonneg_left ((norm_nonneg _).trans ha) (pow_pos hδ n) hl)
  exact ⟨bound, by rw [← he]; exact bound⟩

#print axioms jabNormalizedQuotient
end Q484.Main
