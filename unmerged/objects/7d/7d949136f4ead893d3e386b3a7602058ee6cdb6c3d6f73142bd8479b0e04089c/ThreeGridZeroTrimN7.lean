import Q484.Local.WaveShear
import Q484.Local.OtherQuotient
import Q484.AddChange.Linear
import Q484.Upper.PolyFamilyMerge

namespace Q484.MixedSlots
open Q484.Local Q484.AddChange NumberField

theorem threeGridZeroTrimN7 {K IX X Ω V : Type} [Field K] [NumberField K]
    [Fintype IX] [DecidableEq IX]
    (raw : Ω → Matrix IX IX (MvPolynomial X K)) (perm : V → Equiv.Perm IX)
    (cost limit : ℝ)
    (joint : jointEnvelope (K:=K) (fun z => ∃ u i j d, (raw u i j).coeff d = z) cost)
    (bound : ∀ u (σ : K →+* ℂ) i j d, ‖σ ((raw u i j).coeff d)‖ ≤ (2:ℝ)^limit) :
    let trim : Matrix IX IX K := 1
    let corrected : V × Ω → Matrix IX IX (MvPolynomial X K) := fun s =>
      waveShear (perm s.1) (raw s.2) *
        (waveShear (perm s.1) trim).map (MvPolynomial.C : K →+* MvPolynomial X K)
    jointEnvelope (K:=K) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost ∧
    (∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial X K)) i j).coeff d)‖ ≤
        (2:ℝ)^limit) := by
  intro trim corrected
  have unit : trim.map (MvPolynomial.C : K →+* MvPolynomial X K) = 1 := by
    ext i j : 2
    by_cases h : i = j <;> simp [trim, Matrix.one_apply, h]
  constructor
  · refine joint.mono ?_ le_rfl
    rintro z ⟨s,i,j,d,h⟩
    refine ⟨s.2,perm s.1 i,perm s.1 j,d,?_⟩
    unfold corrected at h
    rw [waveShear_polynomial,unit,mul_one] at h
    exact h
  · intro u σ i j d
    rw [unit,mul_one]
    exact bound u σ i j d

#print axioms threeGridZeroTrimN7
end Q484.MixedSlots
