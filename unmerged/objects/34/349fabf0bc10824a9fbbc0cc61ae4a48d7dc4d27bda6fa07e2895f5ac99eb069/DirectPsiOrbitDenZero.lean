import Q484.SingleCrystal.ChainVectorSection
import Q484.HeightFull.RankMilneAffineOutside
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Main WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (M : ManyNodeVectorModel K) {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
theorem pureValue_zero (out : (0 : M.A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ M.e ⁻¹ᵁ U K 2) :
    M.value (M.pure β 0) = 0 := by
  rw [M.pure_eq β 0 0 (map_zero _) (smul_zero _)]
  simp only [value,map_zero,dif_neg out]

theorem pureZero (W : WeierstrassCurve.Affine F)
    (φ : M.A.pointsOver F →+ Point W) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (a b : K) (image : Set.range M.e = ↑(vectorCubicSet a b)) : M.value (M.pure β 0) = 0 := by
  apply M.pureValue_zero β
  letI : Algebra F ℂ := (NumberField.exists_embedding F ℂ).some.toAlgebra
  letI := NormedField.induced F ℂ (algebraMap F ℂ) (algebraMap F ℂ).injective
  obtain ⟨t,ht,eq⟩ := vectorFieldInfinity (F := F) M.e a b M.he image
  have hz : ¬inChart (t.toMul.left ≫ M.e) 2 := by
    intro hm
    apply (affineCoord_ne (t.toMul.left ≫ M.e) 1 ht 2).mpr hm
    exact (chartEval M.e 1 t.toMul ht 2).symm.trans (congrFun eq 2)
  have hzero : t = 0 := by
    apply inj
    rw [map_zero]
    cases h : φ t with
    | zero => rfl
    | some x y hxy => exact (hz (compat t x y hxy h).choose).elim
  subst t
  exact hz

#print axioms pureZero
end Q484.JointCrystal.ManyNodeVectorModel
