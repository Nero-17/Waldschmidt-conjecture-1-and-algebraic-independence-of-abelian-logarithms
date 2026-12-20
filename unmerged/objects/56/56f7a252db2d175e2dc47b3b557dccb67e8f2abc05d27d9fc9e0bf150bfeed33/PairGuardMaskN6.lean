import Q484.SingleCrystal.PairGuardUnionN6

namespace Q484.HeightGrid
open MvPolynomial Q484.Local

theorem pairGuardMaskN6 {X B V J : Type} [Fintype X] [DecidableEq X] [Fintype B]
    (Y : Type) [Fintype Y] [DecidableEq Y]
    (rows : B → Finset X) (bad : V → B → Finset X) (miss : Finset X)
    (exceeds : V → J → X → Prop)
    (cover : ∀ v j x, exceeds v j x → x ∈ miss ∨ ∃ b, x ∈ bad v b)
    (total : ∑ b, (rows b).card ≤ Fintype.card X)
    {R : ℝ} (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card X)
    (hb : ∀ v b, 2 * ((bad v b).card:ℝ) * R^31 ≤ (rows b).card) :
    ∃ mask : V → Finset X, (∀ v j x, exceeds v j x → x ∈ mask v) ∧
      ∃ deleted : ℕ, (∀ v, (Finset.univ (α := Y) ×ˢ mask v).card ≤ deleted) ∧
        (deleted:ℝ)*R^31 ≤ Fintype.card (Y × X) := by
  obtain ⟨mask, fits, bound⟩ := pairGuardUnionN6 rows bad miss exceeds cover total hR hm hb
  refine ⟨mask, fits, ⌊(Fintype.card (Y × X):ℝ)/R^31⌋₊, ?_, ?_⟩
  · intro v
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), Finset.card_product, Finset.card_univ,
      Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound v) (by positivity)
  · rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

theorem pairGuardMaskFeeN6 {X Y F Vars V J : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Field F]
    {c s₀ deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (mask : V → Finset X)
    (hbad : ∀ v, (Finset.univ (α := Y) ×ˢ mask v).card ≤ deleted)
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card (Y × X))
    (T : Matrix (Y × X) (Y × X) F)
    (lift : V → J → Matrix (Y × X) (Y × X) F) (π : V → Equiv.Perm (Y × X))
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card (Y × X):ℝ)*(2*(s₀:ℝ)))
    (hl : ∀ v j, ((lift v j).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (Y × X):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ R)
    (op : V → J → Matrix (Y × X) (Y × X) (MvPolynomial Vars F)) :
    ∀ v j (τ : MvPolynomial Vars F →+* F),
      let corr := waveShear (π v) T
      let err := (eraseRows (Finset.univ ×ˢ mask v) (op v j) * corr.map
        (C : F →+* MvPolynomial Vars F) + (lift v j).map C).map τ - (op v j).map τ
      (err.rank:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card (Y × X) := by
  intro v j τ
  exact streamGridFee (c:=c) (s₀:=s₀) hR T (lift v j) (π v) _ (hbad v)
    ht (hl v j) hd hc (op v j) τ

#print axioms pairGuardMaskN6
#print axioms pairGuardMaskFeeN6
end Q484.HeightGrid
