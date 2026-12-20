import Q484.SingleCrystal.PairGuardMaskN6

namespace Q484.HeightGrid
open MvPolynomial Q484.Local

theorem pairMaskSeparateN7 {X Y F Vars V J B : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Field F] [Fintype B]
    {c s₀ : ℕ} {R : ℝ} (hR : 0 < R)
    (mask : V → B → Finset X) (budget : V → B → ℝ)
    (small : ∀ v b, ((mask v b).card:ℝ)*R^31 ≤ budget v b)
    (total : ∀ v, ∑ b, budget v b ≤ Fintype.card X)
    (T : Matrix (Y × X) (Y × X) F)
    (lift : V → J → Matrix (Y × X) (Y × X) F) (π : V → Equiv.Perm (Y × X))
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card (Y × X):ℝ)*(2*(s₀:ℝ)))
    (hl : ∀ v j, ((lift v j).rank:ℝ)*R^31 ≤
      ((⌊(Fintype.card (Y × X):ℝ)/R^31⌋₊:ℕ):ℝ)*R^31 +
      (Fintype.card (Y × X):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ R)
    (op : V → J → Matrix (Y × X) (Y × X) (MvPolynomial Vars F)) :
    let joint := fun v => Finset.univ.biUnion (mask v)
    (∀ v b, mask v b ⊆ joint v) ∧
    (∀ v, ((joint v).card:ℝ)*R^31 ≤ Fintype.card X) ∧
    ∀ v j (τ : MvPolynomial Vars F →+* F),
      let corr := waveShear (π v) T
      let err := (eraseRows (Finset.univ ×ˢ joint v) (op v j) * corr.map
        (C : F →+* MvPolynomial Vars F) + (lift v j).map C).map τ - (op v j).map τ
      (err.rank:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card (Y × X) := by
  intro joint
  have bound (v : V) : ((joint v).card:ℝ)*R^31 ≤ Fintype.card X := by
    have hcard : ((joint v).card:ℝ) ≤ ∑ b, ((mask v b).card:ℝ) := by
      unfold joint
      exact_mod_cast (show (Finset.univ.biUnion (mask v)).card ≤ ∑ b, (mask v b).card from Finset.card_biUnion_le)
    refine (mul_le_mul_of_nonneg_right hcard (pow_nonneg hR.le 31)).trans ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun b _ => small v b).trans (total v)
  refine ⟨fun v b _ hx => Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hx⟩,bound,?_⟩
  refine pairGuardMaskFeeN6 (c:=c) (s₀:=s₀) hR joint ?_ ?_ T lift π ht hl hc op
  · intro v
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), Finset.card_product, Finset.card_univ,
      Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound v) (by positivity)
  · rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

#print axioms pairMaskSeparateN7
end Q484.HeightGrid

