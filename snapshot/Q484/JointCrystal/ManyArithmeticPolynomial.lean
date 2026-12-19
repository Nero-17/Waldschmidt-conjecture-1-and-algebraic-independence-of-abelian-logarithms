import Q484.JointCrystal.ManyArithmetic
import Q484.JointCrystal.ManyNodeGrid

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout MvPolynomial
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ] {D : ℕ}

theorem manyGridValueOver_cast (K : Type) [Field K] [CharZero K]
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (y : ManyNode σ D) :
    algebraMap ℚ K (manyGridValueOver ℚ p y) = manyGridValueOver K p y := by
  have e : (Algebra.ofId ℚ K).comp
      (aeval (manyEntries Empty.elim (manyNodeMatrix ℚ y))) =
      aeval (manyEntries Empty.elim (manyNodeMatrix K y)) := by
    ext x
    simp only [AlgHom.comp_apply, aeval_X]
    rcases x with x | ⟨s,j,k⟩
    · exact x.elim
    change algebraMap ℚ K (manyNodeMatrix ℚ y s j k) = manyNodeMatrix K y s j k
    have hq : (manyNodeBlock y (some s) j k : ℚ) = manyNodeMatrix ℚ y s j k :=
      manyNodeBlock_cast y (some s) j k
    rw [← hq, map_intCast]
    exact manyNodeBlock_cast y (some s) j k
  exact DFunLike.congr_fun e p

theorem manyGridValueOver_ne_zero_iff (K : Type) [Field K] [CharZero K]
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (y : ManyNode σ D) :
    manyGridValueOver K p y ≠ 0 ↔ manyGridValue p y ≠ 0 := by
  unfold manyGridValue
  rw [← manyGridValueOver_cast K, ← manyGridValueOver_cast ℂ]
  simp

variable {K : Type} [Field K] [CharZero K]

def manyPolynomialTrace (h : ℕ) (U : Frame ℂ) (B : σ → Frame K)
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (a : ManyNode σ D)
    (hb : ∀ s, (B s).det = 1) (ha : manyGridValue p a ≠ 0)
    (W : Submodule ℂ (Words σ h → ℂ)) (Φ : (Words σ h → ℂ) →L[ℂ] ℂ) (m : ℕ)
    (input : Arithmetic W Φ (manyPhysicalJet h U (manyGridValue p) a) m
      (manyReceivingJet h B a (aeval (manyEntries Empty.elim B) p)
        (manyGridValueOver K p a) = pureCoordinates (2*h) (manyDirection σ K)))
    (hz : aeval (manyEntries Empty.elim B) p = 0) :
    TraceData (aeval (manyEntries Empty.elim B) p) W Φ (fun _ => 1)
      (manyGridValue p) (manyGridVector h U) a ((2:ℝ)^(m^4))⁻¹ :=
  manyArithmeticTrace h U B (manyGridValue p) a _ (manyGridValueOver K p a)
    hb ha W Φ m input hz

end
end Q484.JointCrystal
