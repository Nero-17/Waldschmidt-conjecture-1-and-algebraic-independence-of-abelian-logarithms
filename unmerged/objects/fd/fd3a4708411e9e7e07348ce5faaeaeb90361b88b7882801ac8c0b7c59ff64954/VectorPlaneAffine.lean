import Q484.HeightFull.VectorPlaneEquation
import Q484.HeightFull.VectorAffine
import Q484.AddGraph.ChartGen

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem vectorPlaneAffine {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    (L : PeriodPair) (ker : ∀ z ∈ L.lattice, l z = 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (X Y : ℂ → ℂ)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (a₄ a₆ : K)
    (curve : ∀ z ∉ L.lattice, (Y z/2)^2 = X z^3 + algebraMap K ℂ a₄ * X z + algebraMap K ℂ a₆) :
    VectorAffineModel e ![0,0,0,a₄,a₆] := by
  haveI := Q484.Projection.abelian_integral A
  haveI : Algebra.FiniteType K Γ(A.variety.left,e ⁻¹ᵁ U K 2) :=
    Algebra.FiniteType.of_surjective _ (chartGen A.variety e he 2)
  unfold VectorAffineModel
  apply vectorPlaneSeparate (K := K)
  intro v
  let y : A.pointsOver ℂ := Additive.ofMul (chartPull v ≫ standardMap A e 2)
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 :=
    ((affine_U K 2).preimage e).fromSpec_preimage_self.ge
      (show (chartPull v).left (⊥ : PrimeSpectrum ℂ) ∈ (⊤ : (standardObject A e 2).left.Opens) from trivial)
  have hv : chartPull v = chartPull (ambientEval _ y.toMul hy) := by
    apply standardMap_cancel A e 2
    rw [chartPoint_eq]
    rfl
  have eq (a : Γ(A.variety.left,e ⁻¹ᵁ U K 2)) : v a = ambientEval _ y.toMul hy a := by
    rw [← ambientEval_chartPull v a,hv,ambientEval_chartPull]
  have pt : (pivotRatios e 2 y hy 1)^2 = (pivotRatios e 2 y hy 0)^3 +
      algebraMap K ℂ a₄ * pivotRatios e 2 y hy 0 + algebraMap K ℂ a₆ := by
    obtain ⟨z,hz'⟩ := surj y
    have hn : z ∉ L.lattice := by
      intro h
      have h0 : y = l 0 := hz'.symm.trans ((ker z h).trans (map_zero l).symm)
      exact hz (h0 ▸ hy)
    have hp : pivotRatios e 2 y hy = ![X z,Y z/2,1] := by
      clear hv eq
      revert hy
      rw [← hz']
      exact fun _ => coords z hn
    rw [hp]
    exact curve z hn
  simp only [map_add,map_mul,map_pow,AlgHom.commutes,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ, map_zero,zero_mul,add_zero]
  unfold pivotRatios at pt
  simp only [← eq] at pt
  rw [show (![0,0,0,a₄,a₆] : Fin 5 → K) 2 = 0 from rfl,map_zero,zero_mul,add_zero]
  exact pt

#print axioms vectorPlaneAffine
end Q484.HeightFull


