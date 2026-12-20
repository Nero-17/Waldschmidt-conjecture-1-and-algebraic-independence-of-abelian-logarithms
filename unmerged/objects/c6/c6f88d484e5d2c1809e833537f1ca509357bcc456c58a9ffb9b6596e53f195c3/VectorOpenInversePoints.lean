import Q484.HeightFull.VectorInverseCharts
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (A : AbelianVariety K)

theorem vectorOpenInversePoints (V : A.variety.left.Opens)
    (h : ∀ (F : Type) [Field F] [Algebra K F] (y : A.pointsOver F),
      y.toMul.left (⊥ : PrimeSpectrum F) ∈ V → (-y).toMul.left (⊥ : PrimeSpectrum F) ∈ V) :
    ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ V = V := by
  ext x
  let t := A.variety.left.fromSpecResidueField x
  let φ := Spec.preimage (t ≫ A.variety.hom)
  letI : Algebra K (A.variety.left.residueField x) := φ.hom.toAlgebra
  let y : A.pointsOver (A.variety.left.residueField x) :=
    Additive.ofMul (Over.homMk t (Spec.map_preimage (t ≫ A.variety.hom)).symm)
  have hx : y.toMul.left (⊥ : PrimeSpectrum (A.variety.left.residueField x)) = x :=
    A.variety.left.fromSpecResidueField_apply x _
  have hn : y.toMul ≫ (𝟙 A.variety)⁻¹ = (-y).toMul := by
    have he := map_neg (restrictPoints A.variety y.toMul) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (y.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 A.variety)⁻¹ at he
    rw [Category.comp_id] at he
    exact Additive.ofMul.injective he
  have he : ((𝟙 A.variety)⁻¹).left x = (-y).toMul.left (⊥ : PrimeSpectrum (A.variety.left.residueField x)) := by
    rw [← hn]
    exact congrArg ((𝟙 A.variety)⁻¹).left hx.symm
  change ((𝟙 A.variety)⁻¹).left x ∈ V ↔ x ∈ V
  rw [he]
  exact ⟨fun a => by simpa only [neg_neg,hx] using h _ (-y) a,
    fun a => h _ y (hx.symm ▸ a)⟩

theorem vectorOpenInverseCoordinates (e : A.variety.left ⟶ space (Fin 3) K)
    (h : ∀ (F : Type) [Field F] [Algebra K F] (y : A.pointsOver F) (k : Fin 3),
      y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K k →
      (-y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K k) (k : Fin 3) :
    ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) =
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin 3) K) (longInverseCoordinate 0 0 k) := by
  rw [vectorOpenInversePoints A _ (fun F _ _ y => h F y k)]
  symm
  fin_cases k
  · rfl
  · have eq : longInverseCoordinate (0 : K) 0 1 = -X 1 := by simp [longInverseCoordinate]
    change e ⁻¹ᵁ Proj.basicOpen _ (longInverseCoordinate 0 0 1) = e ⁻¹ᵁ U K 1
    rw [eq]
    ext x
    change -X 1 ∉ (e x).asHomogeneousIdeal.toIdeal ↔ X 1 ∉ (e x).asHomogeneousIdeal.toIdeal
    apply not_congr
    constructor
    · intro hm
      simpa only [neg_neg] using (e x).asHomogeneousIdeal.toIdeal.neg_mem hm
    · exact fun hm => (e x).asHomogeneousIdeal.toIdeal.neg_mem hm
  · rfl

#print axioms vectorOpenInversePoints
#print axioms vectorOpenInverseCoordinates
end Q484.HeightFull
