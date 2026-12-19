import Q484.AddChange.Pivot
import Q484.Geometry.BasicDenominator
import Q484.Main.EvalNonzero
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.AddChange
open Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
variable {L K : Type} [Field L] [Field K] [Algebra L K] {A : AbelianVariety L}
    (V : A.variety.left.Opens) (u : A.variety ⟶ A.variety)
local notation "pt" => (⊥ : PrimeSpectrum K)

theorem rankMilneAffineFraction (hv : IsAffineOpen V)
    (y : A.pointsOver K) (hy : y.toMul.left pt ∈ V)
    (hu : (y.toMul ≫ u).left pt ∈ V) (s : Γ(A.variety.left,V)) :
    ∃ a b : Γ(A.variety.left,V), ambientEval V y.toMul hy b ≠ 0 ∧
      ∀ (z : A.pointsOver K) (hz : z.toMul.left pt ∈ V),
        ambientEval V z.toMul hz b ≠ 0 →
        ∃ h : (z.toMul ≫ u).left pt ∈ V, ambientEval V (z.toMul ≫ u) h s =
          ambientEval V z.toMul hz a / ambientEval V z.toMul hz b := by
  obtain ⟨r,le,hm⟩ := hv.exists_basicOpen_le (V := u.left ⁻¹ᵁ V)
    ⟨y.toMul.left pt,hu⟩ hy
  obtain ⟨n,a,eq⟩ := basicDenominator hv r
    (A.variety.left.presheaf.map (homOfLE le).op (u.left.app V s))
  refine ⟨a*r,r^n*r,?_,?_⟩
  · have hr : ambientEval V y.toMul hy r ≠ 0 := (eval_nonzero _ r hy).mpr hm
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hr) hr
  intro z hz hn
  rw [map_mul,map_pow] at hn
  have hr := right_ne_zero_of_mul hn
  have ht := (eval_nonzero z.toMul.left r hz).mp hr
  refine ⟨le ht,?_⟩
  have h := congrArg (ambientEval _ z.toMul ht) eq
  rw [map_mul,map_pow] at h
  simp only [ambientEval_apply,eval_restrict] at h
  rw [map_mul,map_mul,map_pow,eq_div_iff hn]
  change sectionValue _ (u.left.app V s) z.toMul.left (le ht) *
    (sectionValue _ r z.toMul.left hz ^ n * sectionValue _ r z.toMul.left hz) =
    sectionValue _ a z.toMul.left hz * sectionValue _ r z.toMul.left hz
  rw [h,← mul_assoc,mul_comm (sectionValue _ (u.left.app V s) _ _)]
#print axioms rankMilneAffineFraction
end Q484.HeightFull
