import U29ActualStepContract
import U29LastIdentityPrice
import U29ActualEdgePrice
import Mathlib.Data.Fin.Rev

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

private theorem sharpLogPrice {a v b : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp : v ≤ exp (b * log 2 / a)) : a * (log v / log 2) ≤ b := by
  have hl := Real.log_le_log hv hp
  rw [Real.log_exp] at hl
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ h₂, mul_comm a]
  exact (le_div_iff₀ ha).mp hl

private theorem sharpZeroCost {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f)
    (S : Type) [Fintype S] (x : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] :
    f.cost S x D 0 = 0 := by
  obtain ⟨T,hT,a,p,realize⟩ := hf
  rw [realize.value,(ord T hT).zero,mul_zero]

private theorem sharpLastCorrection (base span den : ℝ) {len last : ℝ}
    (hl : len = last) :
    base + span * den⁻¹ - len * den⁻¹ = base + (span - last) / den := by
  rw [hl, div_eq_mul_inv, sub_mul, add_sub_assoc]

private theorem sharpNonneg {U c h last : ℝ} (hu : 40 ≤ U)
    (hc : 0 ≤ c) (hh : 0 ≤ h) (eta : ℝ)
    (hl : last = 1/2 * sqrt (1 + 4*eta^2)) :
    let g := (sqrt (1 + 4*eta^2) - 1)/2
    0 ≤ c+h+2*g*h+(1+2*g-last)/U^100 := by
  intro g
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) hu
  have hr : 1 ≤ sqrt (1 + 4*eta^2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg eta))))
  have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
  have hd : 0 ≤ 1+2*g-last := by
    unfold g
    linarith only [hl, hr]
  exact add_nonneg (add_nonneg (add_nonneg hc hh) (by positivity))
    (div_nonneg hd (pow_nonneg hU.le 100))

/- Conditional bridge for Q484Recovery067 (the single-node cost used in single,
then 076). Replace the argument four at the call by U29_four on the very same
stepSite j and actualStep, with edge index j.rev.val.  The endpoint part of
066 is discharged here by u29_last_identity_price, with no rounding surcharge.
This does not supply U29_four or certify the parent. -/
theorem u29SharpNodeChainPrice {s d t : ℕ} {U a : ℝ}
    {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f)
    {G : OrdinarySystem (ExtendedSites s)}
    (normal : ProbeNormal f.cost (extendedPosition s U) G a)
    (c h : ℝ) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h)
    (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (V : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (hm : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * V j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v)
    (four : ∀ j : Fin s, f.cost (Bool × Bool) (fun i => extendedPosition s U (stepSite j i))
      (correctionTarget C H) (actualStep (V j) (A j) (B j)) ≤
        edgeExpense s (stationAbscissa s U) U c h j.rev.val) :
    let η := (U^20)⁻¹
    let γ := (sqrt (1 + 4*η^2) - 1)/2
    let last := stationLength (stationAbscissa s U) η s s
    f.cost (ChainSites s) (fun i => extendedPosition s U (.inl i))
      (siteBasis s d t) (chainOutput M R L) ≤
        (t:ℝ) * (c+h+2*γ*h+(1+2*γ-last)/U^100) := by
  intro η γ last
  let x := stationAbscissa s U
  let cost := edgeExpense s x U c h
  let b := stationProjection x s s * c + last * h
  obtain ⟨_,_,_,_,he,geometry,_,_,_,_,total⟩ := u29ActualEdgePrice hs hu hsU c h
  have left := (geometry s le_rfl).1
  have right := (geometry s le_rfl).2.1
  have length : last = 1/2 * sqrt (1 + 4*η^2) := right.symm.trans he
  have sharp : (∑ i ∈ Finset.range s, cost i) + b =
      c+h+2*γ*h+(1+2*γ-last)/U^100 := by
    have mainEq := congrArg₂ (fun u l : ℝ => u*c + l*h) left right
    refine (congrArg (fun v : ℝ => (∑ i ∈ Finset.range s, cost i) + v) mainEq.symm).trans ?_
    exact total.trans (sharpLastCorrection (c+h+2*γ*h) (1+2*γ) (U^100)
      (last := last) right)
  by_cases hz : chainOutput (t := t) M R L = 0
  · rw [hz,sharpZeroCost ord hf]
    exact mul_nonneg (Nat.cast_nonneg t) (sharpNonneg hu hc₀ hh₀ η length)
  have endPrice : f.cost (ExtendedSites s) (extendedPosition s U)
      (transferInput s d C H) (chainFactor M R L (.inr true)) ≤ b := by
    obtain ⟨_,_,hl,hr⟩ := lastGeometry hs hu hsU
    have hb : 0 ≤ b := add_nonneg (mul_nonneg hl hc₀) (mul_nonneg hr hh₀)
    by_cases hzero : chainFactor M R L (.inr true) = 0
    · rw [hzero,sharpZeroCost ord hf]
      exact hb
    rw [normal.value _ _ hzero]
    rcases normal.nonneg.eq_or_lt with h | ha
    · rw [← h, zero_mul]
      exact hb
    have hv := ordinary_one_le _ hzero (G.value (transferInput s d C H))
      (G.value (fun _ => Unit)) (G.mono _ _) G.unit
    exact sharpLogPrice ha (zero_lt_one.trans_le hv)
      (u29_last_identity_price hs hu hsU ord hf normal ha c h hc hh M R L)
  have perm : (∑ j : Fin s, cost j.rev.val) = ∑ i ∈ Finset.range s, cost i := by
    exact (Equiv.sum_comp Fin.revPerm (fun i : Fin s => cost i.val)).trans
      (Fin.sum_univ_eq_sum_range cost s)
  refine (u29_actual_step_contract hs M R L V A B hm normal hz).2.trans ?_
  rw [← sharp]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((Finset.sum_le_sum fun j _ => four j).trans_eq perm) endPrice)
    (Nat.cast_nonneg _)

#print axioms u29SharpNodeChainPrice
end Q484.Unnumbered20
