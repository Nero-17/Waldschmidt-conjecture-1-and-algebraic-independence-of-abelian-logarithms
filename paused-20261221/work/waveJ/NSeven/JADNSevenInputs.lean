import JACNSevenInputs
import JABNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jadMaxChartBound {K M : Type} [Field K] [Field M] [Algebra K M]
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
    (hp : ⊤ ≤ p ⁻¹ᵁ Z) (a X₀ : Γ(E.total.left, V)) (n : ℕ) (δ : ℝ) (hδ : 0 < δ) {I : Type} (coord : I → L) (zero j : I)
    (unitChart : ‖coord j‖ = 1) (sep : δ ≤ ‖coord zero‖) (C : ℝ) :
    let left := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (p.appLE Z ⊤ hp (D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h s)))
    let right := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (p.appLE Z ⊤ hp (f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op s)))
    left X₀ = coord zero / coord j → ‖left a‖ ≤ C →
      δ ^ n ≤ ‖left (X₀ ^ n)‖ ∧ δ ^ n ≤ ‖right (X₀ ^ n)‖ ∧
      left (X₀ ^ n) ≠ 0 ∧ right (X₀ ^ n) ≠ 0 ∧
      left a / left (X₀ ^ n) = right a / right (X₀ ^ n) ∧
      ‖left a / left (X₀ ^ n)‖ ≤ C / δ ^ n ∧ ‖right a / right (X₀ ^ n)‖ ≤ C / δ ^ n := by
  intro left right hcoord ha
  have hx : δ ≤ ‖left X₀‖ := by
    rw [hcoord, norm_div, unitChart, div_one]
    exact sep
  obtain ⟨hl, hr, hnl, hnr, he⟩ := jacMaxChartFraction E D V W hv hw X gen f h base restriction
    U Z u z e p hp a X₀ n δ hδ coord zero j unitChart sep hcoord
  exact ⟨hl, hr, hnl, hnr, he, jabNormalizedQuotient E D V W hv hw X gen f h base restriction
    U Z u z e p hp a X₀ n δ hδ C hx ha⟩

#print axioms jadMaxChartBound
end Q484.Main
