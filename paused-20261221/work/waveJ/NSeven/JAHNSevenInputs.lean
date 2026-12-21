import JADNSevenInputs
import JAGNSevenDomain
open Filter Topology

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jahBallFraction {K M : Type} [Field K] [Field M] [Algebra K M]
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
    {H I T : Type} [Finite I]
    [NormedAddCommGroup H] [IsUltrametricDist H]
    (F : H → H → H) (g exp : H → H) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt exp 0) (linv : ∀ᶠ x in 𝓝 (0 : H), exp (g x) = x)
    (rinv : ∀ᶠ x in 𝓝 (0 : H), g (exp x) = x)
    {L : Type} [NormedField L] [IsUltrametricDist L]
    (eligible : I → T → Prop) (start : T → I → L) (coords : T → H → I → L)
    (c : I → ℝ) (pos : ∀ i, 0 < c i)
    (sep : ∀ i P, eligible i P → c i ≤ ‖start P i‖)
    (bound : ∀ P j, ‖start P j‖ ≤ 1)
    (unit : ∀ P z, ∃ j, ‖coords P z j‖ = 1)
    (err : I → H → ℝ) (small : ∀ i, Tendsto (err i) (𝓝 0) (𝓝 0))
    (cross : ∀ i, ∀ᶠ z in 𝓝 (0 : H), ∀ P, eligible i P → ∀ j,
      ‖start P i * coords P z j - start P j * coords P z i‖ ≤ err i z) (δ : ℝ) (hδ : 0 < δ) 
    (point : T → H → (Spec (CommRingCat.of L) ⟶ D.total.left))
    (a X₀ : Γ(E.total.left, V)) (n : ℕ) (C : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ s < δ ∧
    ∀ i P, eligible i P → ∀ x, ‖x‖ ≤ s → ∀ j, ‖coords P (exp x) j‖ = 1 →
    ∀ hp : ⊤ ≤ (point P (exp x)) ⁻¹ᵁ Z,
    let left := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      ((point P (exp x)).appLE Z ⊤ hp (D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h s)))
    let right := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      ((point P (exp x)).appLE Z ⊤ hp (f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op s)))
    left X₀ = coords P (exp x) i / coords P (exp x) j → ‖left a‖ ≤ C →
      (c i) ^ n ≤ ‖left (X₀ ^ n)‖ ∧ (c i) ^ n ≤ ‖right (X₀ ^ n)‖ ∧
      left (X₀ ^ n) ≠ 0 ∧ right (X₀ ^ n) ≠ 0 ∧
      left a / left (X₀ ^ n) = right a / right (X₀ ^ n) ∧
      ‖left a / left (X₀ ^ n)‖ ≤ C / (c i) ^ n ∧ ‖right a / right (X₀ ^ n)‖ ≤ C / (c i) ^ n := by
  obtain ⟨s, hs, hsr, hδs, ball⟩ := Q484.AddGauss.jagNSeven_cross_inv_ball
    F g exp r hr closed hg law iso he linv rinv eligible start coords c pos sep bound unit err small cross δ hδ
  refine ⟨s, hs, hsr, hδs, ?_⟩
  intro i P hP x hx j hj hp left right hcoord ha
  have hsep : c i ≤ ‖coords P (exp x) i‖ := by
    simpa only [norm_div, hj, div_one] using (ball i P hP x hx j hj).2.2.1
  exact jadMaxChartBound E D V W hv hw X gen f h base restriction U Z u z e
    (point P (exp x)) hp a X₀ n (c i) (pos i) (coords P (exp x)) i j hj hsep C hcoord ha

#print axioms jahBallFraction
end Q484.Main
