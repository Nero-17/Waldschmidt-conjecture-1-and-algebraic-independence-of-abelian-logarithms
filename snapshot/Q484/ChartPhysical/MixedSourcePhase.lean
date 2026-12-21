import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.QuantFull.SourceApproxJet
import Q484.QuantFull.SourceTorus
import Q484.PositiveSection.Character

namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Q484.ReceivingFull
open Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {n dim l m : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

def pureTorusPhase (w : BoundedFrequency l m) (y : Fin l → ℂ) : ℂ :=
  ∑ j : Fin dim, ∑ r : T, ω * (-(w.val (ιe.symm (.inr (.inr (.inr r,e j)))) : ℂ)) *
    y (ιe.symm (.inr (.inr (.inr r,e j))))

def sourceVectorFreq (w : BoundedFrequency l m) (j : Option (Fin dim)) (i : Fin n) : ℤ :=
  -w.val (mixedBlock e (mixedDirectionIndex e ιe) j i)

def sourceTorusFreq (w : BoundedFrequency l m) (r : T) : ℤ :=
  -w.val (ιe.symm (.inr (.inl (.inr r))))

private theorem splitLetters (f : Fin l → ℂ) :
    (∑ i, f i) = f (ιe.symm (.inl ())) +
      (∑ j : Option (Fin dim), ∑ i : Fin n, f (mixedBlock e (mixedDirectionIndex e ιe) j i)) +
      (∑ r : T, f (ιe.symm (.inr (.inl (.inr r))))) +
      (∑ j : Fin dim, ∑ r : T, f (ιe.symm (.inr (.inr (.inr r,e j))))) := by
  have h : (∑ p : (Fin n ⊕ T) × (Fin n ⊕ T), f (ιe.symm (.inr (.inr p)))) =
      (∑ j : Fin dim, ∑ i : Fin n, f (ιe.symm (.inr (.inr (.inl i,e j))))) +
      (∑ j : Fin dim, ∑ r : T, f (ιe.symm (.inr (.inr (.inr r,e j))))) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro j
    rw [Fintype.sum_sum_type, Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp ιe.symm f, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_sum_type, h, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [mixedDirectionBlock_none, mixedDirectionBlock_some]
  abel

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ x : Fin n → ℂ, exp (basis x) = 0 ↔ ∀ i, ∃ a : ℤ, x i = a)

def sourceMarkCorrection (U : V) (z : Fin n ⊕ T → ℂ) (w : BoundedFrequency l m) : ℂ :=
  ω * (-(w.val (ιe.symm (.inl ())) : ℂ)) -
    phase (sourceVectorFreq e ιe w none) (basis.symm U) -
    ∑ r : T, (sourceTorusFreq ιe w r : ℂ) * z (.inr r)

include ker in
theorem mixedSourcePhase (U : V) (z : Fin n ⊕ T → ℂ) (w : BoundedFrequency l m)
    (y : Fin l → ℂ) :
    let h := mixedDirectionIndex e ιe
    let s := y (h.symm (.inl ()))
    (∏ j : Option (Fin dim), character basis exp (sourceVectorFreq e ιe w j)
      (exp (basis (y ∘ mixedBlock e h j) + if j = none then s • U else 0))) *
      Complex.exp (sourceMarkCorrection e ιe basis U z w * s) *
      Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe w) z y) *
      Complex.exp (pureTorusPhase e ιe w y) = Complex.exp (sourceModeLinear w y) := by
  intro h s
  let f := fun i => ω * (-(w.val i : ℂ)) * y i
  have hp (j : Option (Fin dim)) :
      phase (sourceVectorFreq e ιe w j) (y ∘ mixedBlock e h j) =
        ∑ i, f (mixedBlock e h j i) := by
    simp only [phase, sourceVectorFreq, Int.cast_neg, Function.comp_apply, Finset.mul_sum,
      f, h, mul_assoc]
  have hn : phase (sourceVectorFreq e ιe w none)
      ((y ∘ mixedBlock e h none) + s • basis.symm U) =
      phase (sourceVectorFreq e ιe w none) (y ∘ mixedBlock e h none) +
      phase (sourceVectorFreq e ιe w none) (basis.symm U) * s := by
    simp only [phase, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht : torusGridLinear ιe (sourceTorusFreq ιe w) y =
      ∑ r : T, f (ιe.symm (.inr (.inl (.inr r)))) := by
    rw [torusGridLinear_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [sourceTorusFreq, Int.cast_neg, f]
    ring
  rw [Fintype.prod_option]
  simp only [if_true, reduceCtorEq, if_false, add_zero, character_exp basis exp ker]
  rw [show basis (y ∘ mixedBlock e h none) + s • U =
      basis ((y ∘ mixedBlock e h none) + s • basis.symm U) by simp,
    character_exp basis exp ker, hn, ← Complex.exp_sum]
  simp only [← Complex.exp_add, hp]
  rw [sourceModeLinear_apply, splitLetters e ιe, Fintype.sum_option, sourceTorusLinear,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ht]
  simp only [sourceMarkCorrection, pureTorusPhase, f, markLinear, ContinuousLinearMap.proj_apply,
    s, h, mixedDirectionIndex_mark]
  congr 1
  ring

include ker in
theorem mixedSourcePhaseJet (U : V) (z : Fin n ⊕ T → ℂ) (w : BoundedFrequency l m)
    {N : ℕ} [NeZero N] (M : Matrix (Fin l) (Fin l) ℂ)
    (x : FullGrid (Fin n ⊕ T) N) (a : Fin l → ℕ) :
    let h := mixedDirectionIndex e ιe
    holoMultiDeriv (symbolDirections M) a (fun y =>
      let s := y (h.symm (.inl ()))
      (∏ j : Option (Fin dim), character basis exp (sourceVectorFreq e ιe w j)
        (exp (basis (y ∘ mixedBlock e h j) + if j = none then s • U else 0))) *
        Complex.exp (sourceMarkCorrection e ιe basis U z w * s) *
        Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe w) z y) *
        Complex.exp (pureTorusPhase e ιe w y))
      (fun i => (gridPoint (fullGridEquiv _ N x ∘ ιe) i : ℂ)) /
        (∏ i, ((a i).factorial : ℂ)) = mixedMode ιe M w x a := by
  intro h
  rw [← sourceModeJet]
  exact congrArg (fun g : (Fin l → ℂ) → ℂ =>
    holoMultiDeriv (symbolDirections M) a g
      (fun i => (gridPoint (fullGridEquiv _ N x ∘ ιe) i : ℂ)) / (∏ i, ((a i).factorial : ℂ)))
    (funext (mixedSourcePhase e ιe basis exp ker U z w))

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.mixedSourcePhase
#print axioms Q484.ChartPhysical.mixedSourcePhaseJet
