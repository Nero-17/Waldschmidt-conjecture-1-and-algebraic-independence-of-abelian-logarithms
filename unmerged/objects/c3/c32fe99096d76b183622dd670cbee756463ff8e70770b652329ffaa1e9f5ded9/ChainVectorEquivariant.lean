import Q484.SingleCrystal.ChainVectorSection
import Q484.HeightComplex.VectorMarkedGalois
import Q484.HeightComplex.VectorNatural
import Q484.HeightComplex.PoleTorus
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace ManyNodeVectorModel
variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    {N : ℕ} [NeZero N] (M : ManyNodeVectorModel K)

theorem value_equivariant (g : F ≃ₐ[K] F) (Y : M.E.ambientPoints F) :
    g (M.value Y) = M.value (g • Y) := by
  have mem : (M.E.project _ (g • Y)).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2 ↔
      (M.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2 :=
    change_mem g.toAlgHom _ (M.E.project _ Y).toMul
  by_cases hy : (M.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2
  · obtain ⟨b,hb⟩ := vectorSection M.E M.e M.s M.hs 2
    have hy' := mem.mpr hy
    rw [M.value_eq Y hy,M.value_eq _ hy',map_div₀,g.commutes,hb F _ hy M.k,hb F _ hy' M.k]
    exact congrArg (fun x => x / algebraMap K F M.c)
      (vectorEvalGalois M.E _ (b M.k) g Y (g • Y) hy hy' rfl)
  · simp only [value,dif_neg hy,dif_neg (mt mem.mp hy),map_zero]

theorem pure_equivariant (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (g : F ≃ₐ[K] F) (u : M.A.pointsOver F) : M.pure β (g • u) = g • M.pure β u := by
  by_cases hu : N • u = 0
  · obtain ⟨pr,kill⟩ := manyNodeVectorPure M.E M.e β ⟨u,hu⟩
    refine M.pure_eq β _ _ ?_ ?_
    · rw [show M.pure β u = _ from dif_pos hu]
      exact congrArg (fun x => g • x) pr
    · rw [show M.pure β u = _ from dif_pos hu,← smul_comm g N,kill,smul_zero]
  · have hn : N • (g • u) ≠ 0 := by
      rw [← smul_comm g N]
      exact (not_congr (map_eq_zero_iff (DistribMulAction.toAddEquiv (M.A.pointsOver F) g)
        (DistribMulAction.toAddEquiv (M.A.pointsOver F) g).injective)).mpr hu
    simp only [pure,dif_neg hu,dif_neg hn,smul_zero]

#print axioms value_equivariant
#print axioms pure_equivariant
end ManyNodeVectorModel
end
end Q484.JointCrystal
