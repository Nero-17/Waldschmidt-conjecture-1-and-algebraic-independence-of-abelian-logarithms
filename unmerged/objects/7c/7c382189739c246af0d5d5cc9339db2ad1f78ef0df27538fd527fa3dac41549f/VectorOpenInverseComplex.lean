import Q484.HeightFull.VectorOpenInversePoints
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)

theorem vectorOpenComplexLE (V W : A.variety.left.Opens)
    (h : ∀ y : A.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W) : V ≤ W := by
  intro x hx
  by_contra hn
  let f := A.variety.hom
  let p := fieldSpecMap K ℂ
  let π := pullback.fst f p
  let q := pullback.snd f p
  haveI : LocallyOfFiniteType f := by unfold f; infer_instance
  haveI : JacobsonSpace ↥(pullback f p : Scheme) := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨z,hz⟩ := (pullback.fst A.variety.hom (fieldSpecMap K ℂ)).surjective x
  change π z = x at hz
  obtain ⟨a,⟨ha,hb⟩,hc⟩ := nonempty_inter_closedPoints
    (show ((π ⁻¹ᵁ V : Set (pullback f p : Scheme)) ∩ (π ⁻¹ᵁ W : Set (pullback f p : Scheme))ᶜ).Nonempty from
      ⟨z,show π z ∈ V from hz.symm ▸ hx,show π z ∉ W from hz.symm ▸ hn⟩)
    ((π ⁻¹ᵁ V).isOpen.isLocallyClosed.inter (π ⁻¹ᵁ W).isOpen.isClosed_compl.isLocallyClosed)
  let t := pointOfClosedPoint q a hc
  have ht : (t ≫ π) ≫ A.variety.hom = p := by
    change (pointOfClosedPoint (pullback.snd f p) a hc ≫ pullback.fst f p) ≫ f = p
    rw [Category.assoc,pullback.condition,← Category.assoc,pointOfClosedPoint_comp,Category.id_comp]
  let y : A.pointsOver ℂ := Additive.ofMul (Over.homMk (t ≫ π) ht)
  have he : y.toMul.left (⊥ : PrimeSpectrum ℂ) = π a :=
    congrArg π (pointOfClosedPoint_apply q a hc (⊥ : PrimeSpectrum ℂ))
  change π a ∉ W at hb
  exact hb (by rw [← he]; exact h y (by rw [he]; exact ha))

theorem vectorOpenInverseComplex (e : A.variety.left ⟶ space (Fin 3) K)
    (h : ∀ (y : A.pointsOver ℂ) (k : Fin 3),
      y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k →
      (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k) :
    ∀ k : Fin 3, ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) =
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin 3) K) (longInverseCoordinate 0 0 k) := by
  apply vectorOpenInverseCoordinates A e
  intro F _ _ y k hy
  have hn {L : Type} [Field L] [Algebra K L] (z : A.pointsOver L) :
      z.toMul ≫ (𝟙 A.variety)⁻¹ = (-z).toMul := by
    have he := map_neg (restrictPoints A.variety z.toMul) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (z.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (z.toMul ≫ 𝟙 A.variety)⁻¹ at he
    rw [Category.comp_id] at he
    exact Additive.ofMul.injective he
  have hi : e ⁻¹ᵁ U K k ≤ ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) := by
    apply vectorOpenComplexLE A
    intro z hz
    have hh := h z k hz
    rw [← hn z] at hh
    exact hh
  rw [← hn y]
  exact hi hy

#print axioms vectorOpenComplexLE
#print axioms vectorOpenInverseComplex
end Q484.HeightFull
