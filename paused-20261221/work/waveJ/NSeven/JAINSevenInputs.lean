import JAHNSevenInputs
import JAHNSevenRadius
open Filter Topology

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jaiBallFamily {K M : Type} [Field K] [Field M] [Algebra K M]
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
    {Index : Type} [Finite Index] (poly : Index → MvPolynomial I L)
    (a : Index → Γ(E.total.left, V)) (X₀ : Γ(E.total.left, V)) (n : Index → ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∃ s : ℝ, 0 < s ∧ s < r ∧ s < δ ∧
    ∀ k i P, eligible i P → ∀ x, ‖x‖ ≤ s → ∀ j, ‖coords P (exp x) j‖ = 1 →
    ∀ hp : ⊤ ≤ (point P (exp x)) ⁻¹ᵁ Z,
    let left := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      ((point P (exp x)).appLE Z ⊤ hp (D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h s)))
    let right := fun s : Γ(E.total.left, V) => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      ((point P (exp x)).appLE Z ⊤ hp (f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op s)))
    left X₀ = coords P (exp x) i / coords P (exp x) j → (∀ t, ‖coords P (exp x) t‖ ≤ 1) →
    left (a k) = MvPolynomial.eval (fun t => coords P (exp x) t / coords P (exp x) j) (poly k) →
      (c i) ^ (n k) ≤ ‖left (X₀ ^ (n k))‖ ∧ (c i) ^ (n k) ≤ ‖right (X₀ ^ (n k))‖ ∧
      left (X₀ ^ (n k)) ≠ 0 ∧ right (X₀ ^ (n k)) ≠ 0 ∧
      left (a k) / left (X₀ ^ (n k)) = right (a k) / right (X₀ ^ (n k)) ∧
      ‖left (a k) / left (X₀ ^ (n k))‖ ≤ C / (c i) ^ (n k) ∧ ‖right (a k) / right (X₀ ^ (n k))‖ ≤ C / (c i) ^ (n k) := by
  classical
  obtain ⟨C, hC, hpoly⟩ := Q484.AddGauss.jahNSeven_unit_family poly
  choose radius Hrad using fun k => jahBallFraction E D V W hv hw X gen f h base restriction
    U Z u z e F g exp r hr closed hg law iso he linv rinv eligible start coords c pos sep bound
    unit err small cross δ hδ point (a k) X₀ (n k) C
  have common : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ k, s < radius k :=
    Filter.eventually_all.mpr fun k => gt_mem_nhds (Hrad k).1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp common
  let s := min (ε / 2) (min (r / 2) (δ / 2))
  have hs : 0 < s := lt_min (half_pos hε) (lt_min (half_pos hr) (half_pos hδ))
  have hsmall : ∀ k, s < radius k := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨C, hC, s, hs, (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
    (half_lt_self hr)), (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
    (half_lt_self hδ)), ?_⟩
  intro k i P hP x hx j hj hp left right hcoord hunits ha
  have hn : ‖left (a k)‖ ≤ C := by
    rw [ha]
    apply hpoly k
    intro t
    rw [norm_div, hj, div_one]
    exact hunits t
  exact (Hrad k).2.2.2 i P hP x (hx.trans (hsmall k).le) j hj hp hcoord hn

#print axioms jaiBallFamily
end Q484.Main
