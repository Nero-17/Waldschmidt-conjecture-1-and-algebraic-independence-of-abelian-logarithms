import Q484.JointCrystal.ManyArithmeticBlock
import Q484.JointCrystal.ManyNode
import Q484.JointCrystal.Receiving

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout Matrix
noncomputable section
variable {σ K : Type} [DecidableEq σ] [Fintype σ] [Field K] {D : ℕ}

def manyGridVector (h : ℕ) (U : Frame ℂ) (i : ManyNode σ D) : Words σ h → ℂ :=
  pairColumn h U (fun s => U * manyNodeMatrix ℂ i s)

def manyPhysicalJet (h : ℕ) (U : Frame ℂ) (f : ManyNode σ D → ℂ)
    (a i : ManyNode σ D) : Words σ h → ℂ :=
  let B := manyJetBlock (manyNodeMatrix ℂ i)
  tensorCLM (2*h) (manyPeriodBlock σ U * B)
    (polyH (2*h) (tensorPower (2*h)) B (manyJetBlock (manyNodeMatrix ℂ a))
      (manyDirection σ ℂ) (f i) (f a))

theorem manyPhysicalJet_eq (h : ℕ) (U : Frame ℂ) (f : ManyNode σ D → ℂ)
    (a i : ManyNode σ D) :
    manyPhysicalJet h U f a i =
      transformedSample (fun _ => 1) f (manyGridVector h U) a i := by
  let B := manyJetBlock (manyNodeMatrix ℂ i)
  have e := polyH_transformed (2*h) (tensorPower (2*h)) (manyPeriodBlock σ U)
    B (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection σ ℂ) (f i) (f a)
    (tensorCLM (2*h) (manyPeriodBlock σ U * B)).toLinearMap
    (by intros; funext w; simp [tensorPower,Finset.prod_mul_distrib])
    (by intro x; change tensorOp (2*h) _ (tensorPower (2*h) x) = _
        rw [tensorOp_power,Matrix.mulVec_mulVec])
  unfold B at e
  rw [manyDirection_image,manyDirection_image,
    manyJetBlock_det _ (manyNodeMatrix_det ℂ i),one_pow,one_smul] at e
  simpa only [transformedSample,one_smul,one_mul,mul_one,div_one] using e

def manyReceivingJet (h : ℕ) (B : σ → Frame K) (a : ManyNode σ D) (fp fa : K) :
    Words σ h → K :=
  polyH (2*h) (pureCoordinates (2*h)) (manyJetBlock B)
    (manyJetBlock (manyNodeMatrix K a)) (manyDirection σ K) fp fa

theorem manyReceivingJet_zero (h : ℕ) (B : σ → Frame K) (a : ManyNode σ D)
    (fp fa : K) (hb : ∀ s, (B s).det = 1) (hz : fp = 0) :
    manyReceivingJet h B a fp fa = pureCoordinates (2*h) (manyDirection σ K) :=
  polyH_true _ _ _ _ _ _ _ (manyJetBlock_det B hb) hz

def manyArithmeticTrace (h : ℕ) (U : Frame ℂ) (B : σ → Frame K)
    (f : ManyNode σ D → ℂ) (a : ManyNode σ D) (fp fa : K)
    (hb : ∀ s, (B s).det = 1) (ha : f a ≠ 0)
    (W : Submodule ℂ (Words σ h → ℂ)) (Φ : (Words σ h → ℂ) →L[ℂ] ℂ) (m : ℕ)
    (input : Arithmetic W Φ (manyPhysicalJet h U f a) m
      (manyReceivingJet h B a fp fa = pureCoordinates (2*h) (manyDirection σ K)))
    (hz : fp = 0) :
    TraceData fp W Φ (fun _ => 1) f (manyGridVector h U) a ((2:ℝ)^(m^4))⁻¹ := by
  have h0 : manyPhysicalJet h U f a a = 0 := by
    rw [manyPhysicalJet_eq]
    simp [transformedSample,div_self ha]
  have T := input.trace f a h0 fp (manyReceivingJet_zero h B a fp fa hb) hz
  refine T.transport _ _ _ _ id ?_
  intro i
  rw [transformedSample,h0,smul_zero,sub_zero,one_smul]
  exact manyPhysicalJet_eq h U f a i

end
end Q484.JointCrystal
