import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.QuantFull.SourceTorus
import Q484.QuantFull.MixedLeftIdeal

open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Matrix Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.FourierCut
open Q484.ChartPhysical Q484.CompareFull
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n dim l N m : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} {E : VectorExtension A}
    {C : Type*} [AddCommGroup C]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (w : BoundedFrequency l m)
local notation "ω" => (2*Real.pi*Complex.I : ℂ)

def pureColumnIndex (p : Fin dim × T) : Fin l :=
  ιe.symm (.inr (.inr (.inr p.2,e p.1)))

def pureColumnValue (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (p : Fin dim × T) : Fˣ :=
  (label (y.2.2 (e p.1))).2.toMul p.2

def pureColumnFreq (p : Fin dim × T) : ℤ := -w.val (pureColumnIndex e ιe p)

def pureColumnWeight (i : Fin l) : ℤ :=
  ∑ p : Fin dim × T, if i = pureColumnIndex e ιe p then pureColumnFreq e ιe w p else 0

def pureColumnLinear : (Fin l → ℂ) →L[ℂ] ℂ :=
  ∑ p : Fin dim × T, (ω * (pureColumnFreq e ιe w p : ℂ)) •
    (ContinuousLinearMap.proj (pureColumnIndex e ιe p) : (Fin l → ℂ) →L[ℂ] ℂ)

theorem pureColumnFreq_abs (p : Fin dim × T) : |pureColumnFreq e ιe w p| ≤ (m:ℤ) := by
  rw [pureColumnFreq,abs_neg]
  have h := w.property (pureColumnIndex e ιe p)
  rw [abs_le]
  constructor <;> omega

theorem pureColumnWeight_abs (i : Fin l) : |pureColumnWeight e ιe w i| ≤ (m:ℤ) := by
  unfold pureColumnWeight
  by_cases h : ∃ p, i = pureColumnIndex e ιe p
  · obtain ⟨p,rfl⟩ := h
    rw [Finset.sum_eq_single p,if_pos rfl]
    · exact pureColumnFreq_abs e ιe w p
    · intro q _ hq
      refine if_neg (fun he => hq ?_)
      have he' := ιe.symm.injective he
      simp only [Sum.inr.injEq, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at he'
      exact Prod.ext he'.2.symm he'.1.symm
    · simp
  · push Not at h
    simp [h]

theorem pureColumnLinear_sum (y : Fin l → ℂ) :
    pureColumnLinear e ιe w y =
      ∑ p : Fin dim × T, ω * (pureColumnFreq e ιe w p : ℂ) * y (pureColumnIndex e ιe p) := by
  simp [pureColumnLinear]

theorem pureColumnDirections (Ψ : Matrix (Fin n) (Fin n) ℂ) (z : Fin n ⊕ T → ℂ) :
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
    ∀ i, pureColumnLinear e ιe w (symbolDirections M i) = (pureColumnWeight e ιe w i : ℂ) := by
  intro M i
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [pureColumnLinear_sum,pureColumnWeight,Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := (mixedDirections ιe Ψ z (Pi.single i 1)).2.2.2.2 (e p.1) p.2
  have hv : symbolDirections M i (pureColumnIndex e ιe p) =
      (if i = pureColumnIndex e ιe p then (1:ℂ) else 0) / ω := by
    simpa [Function.comp_apply,Pi.single_apply,ite_smul,Finset.sum_apply,
      pureColumnIndex,M,eq_comm] using h
  rw [hv]
  split
  · rw [mul_comm ω, mul_assoc, mul_div_cancel₀ _ hω]
    simp
  · simp

end
end Q484.QuantTheta
