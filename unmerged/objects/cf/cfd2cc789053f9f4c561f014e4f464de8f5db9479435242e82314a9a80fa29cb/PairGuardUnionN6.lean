import Q484.SingleCrystal.DyadicStreamFee

namespace Q484.HeightGrid
open MvPolynomial

theorem pairGuardUnionN6 {X B V J : Type} [Fintype X] [DecidableEq X] [Fintype B]
    (rows : B → Finset X) (bad : V → B → Finset X) (miss : Finset X)
    (exceeds : V → J → X → Prop)
    (cover : ∀ v j x, exceeds v j x → x ∈ miss ∨ ∃ b, x ∈ bad v b)
    (total : ∑ b, (rows b).card ≤ Fintype.card X)
    {R : ℝ} (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card X)
    (hb : ∀ v b, 2 * ((bad v b).card:ℝ) * R^31 ≤ (rows b).card) :
    ∃ mask : V → Finset X, (∀ v j x, exceeds v j x → x ∈ mask v) ∧
      ∀ v, ((mask v).card:ℝ) * R^31 ≤ Fintype.card X := by
  classical
  refine ⟨fun v => miss ∪ Finset.univ.biUnion (bad v), ?_, ?_⟩
  · intro v j x hx
    simpa only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] using
      cover v j x hx
  · intro v
    have hc : ((miss ∪ Finset.univ.biUnion (bad v)).card:ℝ) ≤
        (miss.card:ℝ) + ∑ b, ((bad v b).card:ℝ) := by
      exact_mod_cast (Finset.card_union_le miss (Finset.univ.biUnion (bad v))).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb v b)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hs
    have ht : (∑ b, ((rows b).card:ℝ)) ≤ Fintype.card X := by exact_mod_cast total
    have hp := mul_le_mul_of_nonneg_right hc (pow_nonneg hR.le 31)
    dsimp only
    linarith

#print axioms pairGuardUnionN6
end Q484.HeightGrid
