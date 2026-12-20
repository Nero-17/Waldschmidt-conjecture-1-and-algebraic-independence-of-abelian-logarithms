import Q484.HeightFull.ChosenSampledRates
import Q484.HeightFull.RankStopWavePrecision
import Q484.SignedFull.DirectPsiRowM
namespace Q484.CompareFull.Split
open Q484.Scales Q484.MovingCompare Q484.Signed.Direct Filter
set_option maxHeartbeats 1600000

theorem chosenJointRates {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (hα : α₁ ≤ exponent d k)
    (b₀ a₀ C : ℕ) (hC : b₀+a₀+200 ≤ C) (hb : 2*b₀+95 ≤ C+128)
    {cM : ℝ} (hcm : ((b₀+a₀+271:ℕ):ℝ) ≤ cM) :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    let costU := (m:ℝ)*R^(b₀+a₀+200)*R^70
    let polyCost := P*R^(b₀+14)*R^(b₀+11)*R^70
    let M := (m:ℝ)*R^(b₀+a₀+271)
    let small := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let W₀ := (m:ℝ)*R^((C+130:ℕ):ℝ)
    let lim := P*R^(((C+130:ℕ):ℝ)-1)
    costU ≤ small*Real.log 2 ∧ costU ≤ small ∧ 0 ≤ M ∧
    20*W₀ ≤ P*R^((C+131:ℕ):ℝ) ∧ M ≤ (m:ℝ)*R^cM ∧
    (m:ℝ)*R^25 ≤ M ∧ M ≤ lim ∧ Q484.Scales.precision α₁ m Δ ≤ lim ∧
    costU + 2*polyCost ≤ lim := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 20),
    rankStopWavePrecision scale hα (a:=((C+130:ℕ):ℝ)) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) C])]
    with i hm hd hr hprec
  intro m Δ R P costU polyCost M small W₀ lim
  have hr20 : 20 ≤ R := hr
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd) (by unfold exponent; positivity))
  have hp0 := (Nat.cast_nonneg m (α:=ℝ)).trans hp
  have hy : (m:ℝ)*R^(b₀+a₀+200) ≤ (m:ℝ)*R^C :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hC) (Nat.cast_nonneg _)
  obtain ⟨hcost,harch,hbb,_⟩ := chosenSampledRates m Δ d k C hm hd hr20 (by omega)
    hy hy (cM:=((C+71:ℕ):ℝ)) (cA:=((C+131:ℕ):ℝ)) le_rfl le_rfl
  have hmid : M ≤ P*R^(C+128) := mul_le_mul hp
    (pow_le_pow_right₀ h1 (by omega : b₀+a₀+271 ≤ C+128)) (by positivity) hp0
  have hpoly : polyCost ≤ P*R^(C+128) := by
    unfold polyCost
    rw [mul_assoc P, mul_assoc P, ← pow_add, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hp0
  have hlim : 3*(P*R^(C+128)) ≤ lim := by
    unfold lim
    rw [show ((C+130:ℕ):ℝ)-1 = ((C+129:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast,pow_succ R (C+128),← mul_assoc P,mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmid0 : 0 ≤ P*R^(C+128) := by positivity
  have hrow : costU ≤ M := (psiRowM m R b₀ a₀ (by linarith) hm).2.2.1
  refine ⟨hcost,harch,?_,hbb,?_,?_,?_,hprec,?_⟩
  · unfold M; positivity
  · unfold M
    rw [← Real.rpow_natCast R (b₀+a₀+271)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hcm) (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega : 25 ≤ b₀+a₀+271))
      (Nat.cast_nonneg _)
  · linarith only [hmid,hmid0,hlim]
  · linarith only [hrow,hmid,hpoly,hlim]
#print axioms chosenJointRates
end Q484.CompareFull.Split
