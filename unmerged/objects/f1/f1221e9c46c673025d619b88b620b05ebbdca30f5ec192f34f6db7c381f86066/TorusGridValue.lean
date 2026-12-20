import Q484.Mixed.VectorEmbedding
import Q484.Mixed.VectorTower
import Q484.Readout.GridComplete
import Q484.FourierCut.GridLift

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Geometry Q484.FourierCut CategoryTheory
open scoped CategoryTheory.MonObj Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {U T : Type} [Fintype T] {d N : ℕ} [NeZero N]

def torusGridLinear (ιe : Fin d ≃ Letter (U ⊕ T)) (a : T → ℤ) :
    (Fin d → ℂ) →L[ℂ] ℂ :=
  ∑ r, ((a r : ℂ) * (2 * Real.pi * Complex.I)) •
    (ContinuousLinearMap.proj
      (ιe.symm (.inr (.inl (.inr r)))) : (Fin d → ℂ) →L[ℂ] ℂ)

theorem torusGridLinear_apply (ιe : Fin d ≃ Letter (U ⊕ T)) (a : T → ℤ) (z : Fin d → ℂ) :
    torusGridLinear ιe a z =
      ∑ r, (a r : ℂ) * (2 * Real.pi * Complex.I) * z (ιe.symm (.inr (.inl (.inr r)))) := by
  simp [torusGridLinear]

theorem torusGridValue_of_exp (ιe : Fin d ≃ Letter (U ⊕ T)) (a : T → ℤ)
    (p : FullGrid (U ⊕ T) N) (ζ : T → ℂ)
    (hζ : ∀ r, ζ r = Complex.exp (((p.2.1 (.inr r)).val : ℂ) / (N : ℂ) *
      (2 * Real.pi * Complex.I))) :
    Complex.exp (torusGridLinear ιe a
      (fun j => (Q484.FourierCut.gridPoint (fullGridEquiv _ N p ∘ ιe) j : ℂ))) = ∏ r, ζ r ^ a r := by
  rw [torusGridLinear_apply, Complex.exp_sum]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hζ, ← Complex.exp_int_mul]
  congr 1
  simp only [Q484.FourierCut.gridPoint, Function.comp_apply, Equiv.apply_symm_apply, fullGridEquiv_inr,
    gridBlockEquiv_inl, Complex.ofReal_div, Complex.ofReal_natCast]
  change (a r : ℂ) * (2 * Real.pi * Complex.I) * (((p.2.1 (.inr r)).val : ℂ) / N) = _
  ring

variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} (E : VectorExtension A)
    {C : Type*} [AddCommGroup C]

theorem torusGridValue (expE : (U → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)
    (ιe : Fin d ≃ Letter (U ⊕ T)) (a : T → ℤ) (p : FullGrid (U ⊕ T) N) :
    Complex.exp (torusGridLinear ιe a
      (fun j => (Q484.FourierCut.gridPoint (fullGridEquiv _ N p ∘ ιe) j : ℂ))) =
      ∏ r, (σ.comp (algebraMap F L)) ((label p.2.1).2.toMul r : F) ^ a r := by
  apply torusGridValue_of_exp ιe a p
  intro r
  have h := congrArg (fun z : C × Additive (T → ℂˣ) => (z.2.toMul r : ℂ)) (hlab p.2.1)
  change (σ.comp (algebraMap F L)) ((label p.2.1).2.toMul r : F) =
    Complex.exp (((((p.2.1 (.inr r)).val : ℤ) : ℂ) / N) * (2 * Real.pi * Complex.I)) at h
  simpa only [Int.cast_natCast] using h

#print axioms torusGridValue
end
end Q484.Mixed


