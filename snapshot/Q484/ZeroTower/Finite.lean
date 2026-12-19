import Q484.MixedFull.TrueVectorHeight
import Q484.Geometry.SectionExtension
import Q484.Projection.GGKCoefficients

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical

namespace Q484.ZeroTower
open Q484.Geometry Q484.Local Q484.Projection Q484.Readout
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {K ρ : Type} [Field K] [Fintype ρ] {A : AbelianVariety K}
    (E : VectorExtension A) {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)

theorem zeroTowerMem {F : Type} [Field F] [Algebra K F]
    [Subsingleton (E.ambientPoints F)] (P : E.ambientPoints F) :
    P.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U := by
  rw [Subsingleton.elim P (Additive.ofMul (fieldPointArrow K F ≫ base))]
  change base.left ((fieldSpecMap K F) (⊥ : PrimeSpectrum F)) ∈ C.U
  rw [Subsingleton.elim (α := PrimeSpectrum K) ((fieldSpecMap K F) (⊥ : PrimeSpectrum F)) ⊥]
  exact C.he

theorem zeroTowerEval {F : Type} [Field F] [Algebra K F]
    [Subsingleton (E.ambientPoints F)] (P : E.ambientPoints F)
    (keep : P.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (t : ρ) :
    sectionValue C.U (C.coord t) P.toMul.left keep =
      algebraMap K F (C.evalK base C.he t) := by
  revert keep
  rw [Subsingleton.elim P (Additive.ofMul (fieldPointArrow K F ≫ base))]
  intro keep
  exact C.eval_fieldPointArrow (L := F) base keep C.he t

/-- All finite places use the same fixed coefficients, independently of the division level. -/
theorem zeroTowerFinite [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : IntermediateField K Ω) [NumberField F]
      [Subsingleton (E.ambientPoints F)], ∃ f : FinitePlace F → ℝ,
      (∀ v, 0 ≤ f v) ∧ (∀ r, coefficientCost r f (fun _ => 0) ≤ H) ∧
      ∀ (v : FinitePlace F) (P : E.ambientPoints F)
        (keep : P.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) t,
        v (sectionValue C.U (C.coord t) P.toMul.left keep) ≤ Real.exp (f v) := by
  obtain ⟨H,hH,h⟩ := ggkCoefficients (fun t =>
    (MvPolynomial.C (C.evalK base C.he t) : MvPolynomial Unit K))
  refine ⟨H,hH,?_⟩
  intro F _ _
  obtain ⟨f,a,hf,ha,fin,_,cost⟩ := h F
  refine ⟨f,hf,?_,?_⟩
  · intro r
    refine le_trans ?_ (cost r)
    unfold coefficientCost
    refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
    exact mul_le_mul_of_nonneg_left (ha v) (by positivity)
  · intro v P keep t
    rw [zeroTowerEval E C P keep t]
    exact fin v _ ⟨t,0,by simp⟩

#print axioms zeroTowerFinite
end Q484.ZeroTower
