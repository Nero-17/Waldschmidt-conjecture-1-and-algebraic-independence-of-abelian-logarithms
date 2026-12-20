import Q484.HeightFull.VectorChordRegular
import Q484.Local.HyperplaneChart
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem markedAffineStandard {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (u : ℂ →+ A.pointsOver ℂ) (x : ℂ)
    (chart : ∃ a : I, ∃ g : ℂ → I → ℂ, (∀ j, AnalyticAt ℂ (fun t => g t j) x) ∧
      ∀ᶠ t in 𝓝 x, ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K a,
        g t = pivotRatios e a (u t) h) :
    ∃ V : A.variety.left.Opens, IsAffineOpen V ∧
      (∀ᶠ z in 𝓝 x, (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) ∧
      ∀ a : Γ(A.variety.left,V), ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
        ∀ᶠ z in 𝓝 x, ∀ hz, ambientEval V (u z).toMul hz a = g z := by
  obtain ⟨i,g,hg,eg⟩ := chart
  refine ⟨_,hyperplane_affine e i,eg.mono (fun _ h => h.choose),?_⟩
  intro a
  obtain ⟨P,rfl⟩ := chartGen A.variety e he i a
  refine ⟨fun z => MvPolynomial.aeval (g z) P,?_,?_⟩
  · induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C]; exact analyticAt_const
    | add a b ia ib => simp only [map_add]; exact ia.add ib
    | mul_X a j ia => simp only [map_mul,MvPolynomial.aeval_X]; exact ia.mul (hg j)
  · filter_upwards [eg] with z hz
    intro h
    rw [hz.choose_spec,MvPolynomial.comp_aeval_apply]
    rfl
#print axioms markedAffineStandard
end Q484.HeightFull
