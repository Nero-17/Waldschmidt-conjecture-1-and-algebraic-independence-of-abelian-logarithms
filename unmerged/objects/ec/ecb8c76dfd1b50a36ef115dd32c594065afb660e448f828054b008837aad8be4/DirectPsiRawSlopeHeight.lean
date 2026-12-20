import Q484.SignedFull.DirectPsiRawSlopeScale
import Q484.SignedFull.DirectPsiRawHeight

namespace Q484.Signed.Direct
open NumberField Q484.Local Q484.Smooth Q484.Scales Filter
open scoped Classical NumberField

theorem psiRawSlopeHeight (d v w a : ℕ) (C Z : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    ∀ {F Y V : Type} [Field F] [NumberField F] (pt : Y → V → F) (H : ℝ)
      (A' : InfinitePlace F → ℝ),
      (∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) H) → H ≤ R^a →
      (∀ l, A' l ≤ R^a) →
      ∃ A : Y → InfinitePlace F → ℝ, (∀ y l, 0 ≤ A y l) ∧
        (∀ (l : InfinitePlace F) y j, ‖l.embedding (pt y j)‖ ≤ Real.exp (A y l)) ∧
        (∀ y, coefficientCost ∅ (fun _ => 0) (A y) +
          coefficientCost ∅ (fun _ => 0) (fun l => psiRawSlope d v w C (A y l)) +
          ((d:ℝ)+1)*Real.log 2 ≤ R^(a+1)) ∧
        (∀ l, A' l + psiRawSlope d v w C (A' l) +
          ((d:ℝ)+1)*Real.log 2 ≤ R^(a+1)) ∧
        ∀ D : ℝ, D ≤ R^a → Z+((w:ℝ)+1)*D ≤ R^(a+1) := by
  filter_upwards [psiRawSlopeScale d v w a C,
    smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (max 0 Z + ((w:ℝ)+1)))] with m hs hr hz
  intro R F Y V _ _ pt H A' height hH ha
  obtain ⟨A,hA,hall,hcost⟩ := rawPsiRow_arch pt height
  have h1 : 1 ≤ R^a := one_le_pow₀ hr
  have h0 : 0 ≤ R^a := zero_le_one.trans h1
  refine ⟨A,hA,hall,fun y => (hs F (A y) 0 ((hcost y).trans hH) h0).1,?_,?_⟩
  · intro l
    exact (hs F (fun _ => 0) (A' l) (by rw [psiRowCost_const]; exact h0) (ha l)).2
  · intro D hD
    have hz' := (le_max_right (0:ℝ) Z).trans
      (le_mul_of_one_le_right (le_max_left _ _) h1)
    rw [pow_succ]
    change max 0 Z + ((w:ℝ)+1) ≤ R at hz
    linarith only [hz',mul_le_mul_of_nonneg_right hz h0,
      mul_le_mul_of_nonneg_left hD (show 0 ≤ (w:ℝ)+1 by positivity)]

#print axioms psiRawSlopeHeight
end Q484.Signed.Direct
