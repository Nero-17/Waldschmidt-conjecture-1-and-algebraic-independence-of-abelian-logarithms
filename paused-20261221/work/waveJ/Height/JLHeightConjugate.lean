import JKHeightSegre
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)

include ha hb in
theorem segreChartConjugate :
    ∃ (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (w : Fin n × Fin n → T), w (a,b) = 1 ∧
      ∀ ρ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K,
        ∃ (ha' : (heightGeometricPoint A ρ z).toMul.left
            (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
          (hb' : (-(heightGeometricPoint A ρ z)).toMul.left
            (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b),
          ∀ i j, (ρ.comp T.val) (w (i,j)) =
            pivotRatios e a (heightGeometricPoint A ρ z) ha' i *
            pivotRatios e b (-(heightGeometricPoint A ρ z)) hb' j := by
  obtain ⟨T,hT,w,hw,col,row,prod⟩ := segreChartField e z a b ha hb
  refine ⟨T,hT,w,hw,?_⟩
  intro ρ
  have ha' : (heightGeometricPoint A ρ z).toMul.left
      (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a := by
    rw [heightGeometricPoint_left]
    exact ha
  have hb' : (-(heightGeometricPoint A ρ z)).toMul.left
      (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b := by
    rw [← map_neg, heightGeometricPoint_left]
    exact hb
  refine ⟨ha',hb',?_⟩
  intro i j
  have hc : (-(heightGeometricPoint A ρ z)).toMul.left =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ (-z).toMul.left := by
    rw [← map_neg]
    rfl
  rw [pivotRatios_map e a ρ z _ rfl ha ha' i,
      pivotRatios_map e b ρ (-z) _ hc hb hb' j, AlgHom.comp_apply,
      prod i j, map_mul, col, row, map_mul]

end Q484.AddChange
