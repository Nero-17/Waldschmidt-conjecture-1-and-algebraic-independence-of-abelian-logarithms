import JZNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jaaNormalizedFraction {K M : Type} [Field K] [Field M] [Algebra K M]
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
    (hp : ⊤ ≤ p ⁻¹ᵁ Z) (a X₀ : Γ(E.total.left, V)) (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    let left := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (p.appLE Z ⊤ hp (D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h s)))
    let right := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (p.appLE Z ⊤ hp (f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op s)))
    δ ≤ ‖left X₀‖ →
      δ ^ n ≤ ‖left (X₀ ^ n)‖ ∧ δ ^ n ≤ ‖right (X₀ ^ n)‖ ∧
      left (X₀ ^ n) ≠ 0 ∧ right (X₀ ^ n) ≠ 0 ∧
      left a / left (X₀ ^ n) = right a / right (X₀ ^ n) := by
  intro left right hx
  have hpw : left (X₀ ^ n) = left X₀ ^ n := by
    simp only [left, map_pow]
  have hl : δ ^ n ≤ ‖left (X₀ ^ n)‖ := by
    rw [hpw, norm_pow]
    exact pow_le_pow_left₀ hδ.le hx n
  have hn : left (X₀ ^ n) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (pow_pos hδ n) hl)
  have he : left (X₀ ^ n) = right (X₀ ^ n) :=
    jySectionsPoint E D V W hv hw X gen f h base restriction U Z u z e p hp (X₀ ^ n)
  refine ⟨hl, ?_, jzSectionsFraction E D V W hv hw X gen f h base restriction U Z u z e p hp a (X₀ ^ n) hn⟩
  rw [← he]
  exact hl

#print axioms jaaNormalizedFraction
end Q484.Main
