import Q484.HeightComplex.VectorMarkedGalois
import Q484.HeightComplex.VectorChartLift

namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height.MarkedProjectionData Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (k : Fin E.degree) (c : K) (N : ℕ)

def manyPairVector (x : A.pointsOver F) : F :=
  let y := chartLift E e s N x
  if h : (E.project _ y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2 then
    vectorAt E y (sectionValueAt E e s 2 (E.project _ y) h) k / algebraMap K F c
  else 0

theorem manyPairVector_act (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hN : N ≠ 0) (g : F ≃ₐ[K] F) (x : A.pointsOver F) :
    g (manyPairVector E e s k c N x) = manyPairVector E e s k c N (g • x) := by
  obtain ⟨b,hb⟩ := vectorSection E e s hs 2
  let y := chartLift E e s N x
  have eq : chartLift E e s N (g • x) = changePoint E g.toAlgHom y :=
    chartLift_natural E e s hN g x
  have hc : (E.project _ (chartLift E e s N (g • x))).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2 ↔
      (E.project _ y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2 := by
    rw [chartLift_natural E e s hN]
    have hp : E.project _ (g • y) = g • E.project _ y :=
      congrArg Additive.ofMul (Category.assoc (galoisArrow g) y.toMul E.projection)
    exact (congrArg (fun a : A.pointsOver F => a.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2) hp).to_iff.trans
      (change_mem g.toAlgHom _ (E.project _ y).toMul)
  unfold manyPairVector
  dsimp only
  by_cases h : (E.project _ y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2
  · rw [dif_pos h,dif_pos (hc.mpr h),hb F _ h k,hb F _ (hc.mpr h) k,map_div₀,g.commutes]
    exact congrArg (fun z => z / algebraMap K F c)
      (vectorEvalGalois E _ (b k) g _ _ h (hc.mpr h) eq)
  · rw [dif_neg h,dif_neg (mt hc.mp h),map_zero]

#print axioms manyPairVector_act
end
end Q484.JointCrystal
