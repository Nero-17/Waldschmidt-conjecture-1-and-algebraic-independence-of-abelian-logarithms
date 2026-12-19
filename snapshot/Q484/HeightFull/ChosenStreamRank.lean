import Q484.HeightFull.MarkedJetDeleted
import Q484.Scales.LogScale
namespace Q484.HeightGrid
open Q484.Scales Q484.Smooth Filter
open scoped Classical

theorem chosenStreamScale (c s₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2^40 ≤ smoothR m ∧ 2 ≤ smoothR m ∧
      (s₀:ℝ) ≤ (smoothR m)^64 ∧ 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m := by
  filter_upwards [smooth_top.eventually (eventually_ge_atTop (2^40)),
    smooth_top.eventually (eventually_ge_atTop (2+2*(c:ℝ)+4*(s₀:ℝ)))] with m h h'
  have h2 : 2 ≤ smoothR m := le_trans (by norm_num) h
  refine ⟨h,h2,?_,h'⟩
  exact le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) c, Nat.cast_nonneg (α:=ℝ) s₀] : (s₀:ℝ) ≤ smoothR m)
    (le_self_pow₀ (by linarith) (by decide : 64 ≠ 0))

theorem chosenStreamRank {F X Y W S : Type} [Field F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m c s₀ : ℕ}
    (hr : 2^40 ≤ smoothR m) (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (except : W → S → Finset Y) (T U : Matrix (X × Y) (X × Y) F)
    (lift : W → S → Matrix (X × Y) (X × Y) F) :
    let deleted := Fintype.card X * (Fintype.card Y / ⌊smoothR m⌋₊^40)
    let mask := fun w u => (Finset.univ (α := X)) ×ˢ except w u
    (∀ w u, Fintype.card X * (except w u).card ≤ deleted) →
    ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (X × Y):ℝ)*(2*(s₀:ℝ)) →
    ((1-U).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (X × Y):ℝ)*(2*(c:ℝ)) →
    (∀ w u, ((lift w u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card (X × Y):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ))) →
    (∀ w u, (mask w u).card ≤ deleted) ∧
    ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (X × Y):ℝ)*(2*(s₀:ℝ)) ∧
    (∀ w u, ((lift w u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card (X × Y):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ))) ∧
    (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (X × Y) ∧
    2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m ∧
    ((1-U).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (X × Y):ℝ)*(2*(c:ℝ)) ∧
    2*(c:ℝ) ≤ smoothR m := by
  intro deleted mask hb ht hu hl
  refine ⟨?_,ht,hl,?_,hc,hu,by linarith [Nat.cast_nonneg (α:=ℝ) s₀]⟩
  · simpa only [mask,Finset.card_product,Finset.card_univ] using hb
  · rw [Fintype.card_prod]
    exact Q484.ReceivingFull.chosen_deleted_alpha _ _ hr
#print axioms chosenStreamScale
#print axioms chosenStreamRank
end Q484.HeightGrid
