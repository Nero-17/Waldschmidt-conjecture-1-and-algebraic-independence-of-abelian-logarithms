import JMHeightConjugate
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem segreConjugate_common_bound
    {K F G : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field G] [NumberField G] [Algebra K F] [Algebra K G]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K))
    (ρ rho₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) (a b c d : Fin n)
    (ha : (heightGeometricPoint A ρ z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-(heightGeometricPoint A ρ z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (hc : (heightGeometricPoint A rho₂ z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-(heightGeometricPoint A rho₂ z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : G →ₐ[K] AlgebraicClosure K)
    (x : Fin n × Fin n → F) (y : Fin n × Fin n → G)
    (hx : ∀ i j, σ (x (i,j) / x (a,b)) =
      pivotRatios e a (heightGeometricPoint A ρ z) ha i *
      pivotRatios e b (-(heightGeometricPoint A ρ z)) hb j)
    (hy : ∀ i j, τ (y (i,j) / y (c,d)) =
      pivotRatios e c (heightGeometricPoint A rho₂ z) hc i *
      pivotRatios e d (-(heightGeometricPoint A rho₂ z)) hd j)
    (H C : ℝ) (bound : |Height.logHeight x / Module.finrank ℚ F - H| ≤ C) :
    ∃ (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (w : Fin n × Fin n → T), w (a,b) = 1 ∧
      (∀ i j, T.val (w (i,j)) = pivotRatios e a z
        (by rw [← heightGeometricPoint_left A ρ z]; exact ha) i *
        pivotRatios e b (-z) (by rw [← heightGeometricPoint_left A ρ (-z), map_neg]; exact hb) j) ∧
      Height.logHeight x / Module.finrank ℚ F = Height.logHeight w / Module.finrank ℚ T ∧
      Height.logHeight y / Module.finrank ℚ G = Height.logHeight w / Module.finrank ℚ T ∧
      |Height.logHeight w / Module.finrank ℚ T - H| ≤ C ∧
      |Height.logHeight y / Module.finrank ℚ G - H| ≤ C := by
  have h₁ : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a := by
    rw [← heightGeometricPoint_left A ρ z]
    exact ha
  have h₂ : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b := by
    rw [← heightGeometricPoint_left A ρ (-z), map_neg]
    exact hb
  obtain ⟨T,hT,w,hw,col,row,prod⟩ := segreChartField e z a b h₁ h₂
  letI : NumberField T := hT
  have coords (i j : Fin n) : T.val (w (i,j)) =
      pivotRatios e a z h₁ i * pivotRatios e b (-z) h₂ j := by
    rw [prod i j, map_mul, col, row]
  have hneg : (-(heightGeometricPoint A ρ z)).toMul.left =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ (-z).toMul.left := by
    rw [← map_neg]
    rfl
  have ex := segreChartHeight_independent e (heightGeometricPoint A ρ z) a b a b
    ha hb ha hb σ (ρ.comp T.val) x w hx (by
      intro i j
      rw [hw, div_one, AlgHom.comp_apply, coords, map_mul,
        pivotRatios_map e a ρ z _ rfl h₁ ha i,
        pivotRatios_map e b ρ (-z) _ hneg h₂ hb j])
  have eq := segreConjugateHeight_independent e z ρ rho₂ a b c d ha hb hc hd σ τ x y hx hy
  exact ⟨T,hT,w,hw,coords,ex,eq.symm.trans ex,
    by rw [← ex]; exact bound, by rw [← eq]; exact bound⟩

end Q484.AddChange
