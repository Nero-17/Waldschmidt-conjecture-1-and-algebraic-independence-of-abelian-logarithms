import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.ProjectiveChartEquiv

open MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart.DegreeOne
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
variable {I : Type} (K : Type) [Field K] (i : I)

local instance pivotModule : Module (chartRing K i) (loc K i) :=
  Module.compHom (loc K i) (forgetDegree K i)

local instance pivotSMul : SMul (chartRing K i) (loc K i) :=
  ⟨fun z x => forgetDegree K i z * x⟩

def multiplyPivot : chartRing K i →ₗ[chartRing K i] loc K i :=
  LinearMap.toSpanSingleton (chartRing K i) (loc K i) (inc K i (X i))

theorem multiplyPivot_apply (z : chartRing K i) :
    multiplyPivot K i z = forgetDegree K i z * inc K i (X i) := by
  rfl

theorem multiplyPivot_injective : Function.Injective (multiplyPivot K i) := by
  intro z w h
  rw [multiplyPivot_apply, multiplyPivot_apply] at h
  have hu : IsUnit (inc K i (X i)) := IsLocalization.Away.algebraMap_isUnit _
  exact (ext_iff_val _ _).mpr (hu.mul_right_cancel h)

def sections : Submodule (chartRing K i) (loc K i) := LinearMap.range (multiplyPivot K i)

def fraction (n : ℕ) (p : MvPolynomial I K) : loc K i :=
  IsLocalization.mk' (loc K i) p
    (⟨X i ^ n, ⟨n,rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial I K))

theorem fraction_clear (n : ℕ) (p : MvPolynomial I K) :
    fraction K i n p * inc K i (X i) ^ n = inc K i p := by
  rw [← map_pow]
  exact IsLocalization.mk'_spec (loc K i) p
    (⟨X i ^ n, ⟨n,rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial I K))

theorem mem_sections (x : loc K i) :
    x ∈ sections K i ↔ ∃ (n : ℕ) (p : MvPolynomial I K),
      p.IsHomogeneous (n+1) ∧ x = fraction K i n p := by
  have hu : IsUnit (inc K i (X i)) := IsLocalization.Away.algebraMap_isUnit _
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (grading I K) (degree_X K i) z
    have hn : p.IsHomogeneous n := by simpa using hp
    refine ⟨n,p * X i,hn.mul (isHomogeneous_X K i),?_⟩
    apply (hu.pow n).mul_right_cancel
    rw [multiplyPivot_apply, fraction_clear, map_mul, clear_mk K i n p hp, mul_right_comm]
  · rintro ⟨n,p,hp,rfl⟩
    refine ⟨homogenize K i (specialize K i p),?_⟩
    apply (hu.pow n).mul_right_cancel
    rw [multiplyPivot_apply, fraction_clear, normalized_eval K i p (n+1) hp, pow_succ,
      mul_right_comm, mul_assoc]

def coefficientEquiv : chartRing K i ≃ₗ[chartRing K i] sections K i :=
  LinearEquiv.ofInjective (multiplyPivot K i) (multiplyPivot_injective K i)

def pivotBasis : Module.Basis Unit (chartRing K i) (sections K i) :=
  (Module.Basis.singleton Unit (chartRing K i)).map (coefficientEquiv K i)

theorem pivotBasis_val : (pivotBasis K i ()).val = inc K i (X i) := by
  rw [pivotBasis,Module.Basis.map_apply,Module.Basis.singleton_apply]
  change multiplyPivot K i 1 = _
  rw [multiplyPivot_apply,map_one,one_mul]

def coordinates : (I →₀ chartRing K i) →ₗ[chartRing K i] sections K i :=
  (coefficientEquiv K i).toLinearMap.comp (Finsupp.linearCombination (chartRing K i) (ratio K i))

theorem coordinates_single (k : I) :
    (coordinates K i (Finsupp.single k 1)).val = inc K i (X k) := by
  rw [coordinates,LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul]
  change multiplyPivot K i (ratio K i k) = _
  exact (multiplyPivot_apply K i _).trans (clear_ratio K i k).symm

theorem coordinates_surjective : Function.Surjective (coordinates K i) := by
  intro y
  obtain ⟨z,rfl⟩ := (coefficientEquiv K i).surjective y
  refine ⟨Finsupp.single i z,?_⟩
  rw [coordinates,LinearMap.comp_apply,Finsupp.linearCombination_single,ratio_diag,smul_eq_mul,mul_one] <;> rfl

theorem coordinates_kernel (c : I →₀ chartRing K i) :
    c ∈ LinearMap.ker (coordinates K i) ↔
      (∑ k ∈ c.support, c k * ratio K i k) = 0 := by
  rw [LinearMap.mem_ker]
  change coefficientEquiv K i (Finsupp.linearCombination (chartRing K i) (ratio K i) c) = 0 ↔ _
  constructor
  · intro h
    apply (coefficientEquiv K i).injective
    rw [map_zero]
    exact h
  · intro h
    have hz : Finsupp.linearCombination (chartRing K i) (ratio K i) c = 0 := h
    rw [hz, map_zero]

#print axioms mem_sections
#print axioms pivotBasis_val
#print axioms coordinates_single
#print axioms coordinates_surjective
#print axioms coordinates_kernel
end
end Q484.Projection.ProjectiveChart.DegreeOne
