import Q484.MixedSlots.ThreeShiftFeesN7
import Q484.MixedSlots.ThreeShiftConsecutiveN6
namespace Q484.MixedSlots
open Finset
open scoped Classical
theorem threeShiftSparseFeesN7 {G B V W : Type} [AddCommGroup G] 
    [Nonempty B] {E : B → Type} [∀ b, AddCommGroup (E b)]
    (π : ∀ b, G →+ E b) (t : G) {N p c : ℕ} (hp : 0 < p) (hN : p^2 ≤ N)
    (order : ∀ b, addOrderOf (π b t) = N) (base : G)
    (R : ℝ) (hR : R ≤ p) (exc : V → Finset G) (bad : W → Finset G)
    {L : Type} [Fintype L] (hc : Fintype.card L ≤ c)
    (proj : L → B) (hit : V ⊕ W → L → G → Prop)
    (cover : ∀ v z, z ∈ Sum.elim exc bad v → ∃ l, hit v l z)
    (sep : ∀ v l y z, hit v l y → hit v l z →
      N • (π (proj l) y - π (proj l) z) = 0 → π (proj l) y = π (proj l) z)
    {m : ℕ} {r C u H b : ℝ} (hr : 64 ≤ r) (hc' : (c : ℝ) ≤ r) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u) (he : p = ⌈r^31⌉₊)
    (hH : H ≤ (m:ℝ)*r^C) (hb : b ≤ (m:ℝ)*r^C) :
    let Z := (m:ℝ)*r^u/4
    ∃ sample : Finset G, sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ R ≤ p ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  intro Z
  obtain ⟨s,hs,hne,hcard,inj⟩ := threeShiftConsecutiveN6 π t hp hN order base
  have both (v : V ⊕ W) (x : G) :
      (s.filter fun y => x+y ∈ Sum.elim exc bad v).card ≤ c := by
    let rows := fun l => s.filter fun y => hit v l (x+y)
    refine le_trans (card_le_card (t := univ.biUnion rows) ?_) ?_
    · intro y hy
      obtain ⟨h,hz⟩ := mem_filter.mp hy
      obtain ⟨l,hl⟩ := cover v _ hz
      exact mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨h,hl⟩⟩
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) ?_).trans (by simpa using hc))
    intro l _
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    obtain ⟨h3,h4⟩ := mem_filter.mp hz
    apply inj (proj l) x h1 h3
    apply sep v l _ _ h2 h4
    subst s
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨j,_,rfl⟩ := mem_image.mp h3
    have kill : N • π (proj l) t = 0 := by rw [← order (proj l),addOrderOf_nsmul_eq_zero]
    simp only [map_add,map_nsmul,smul_sub,smul_add,smul_comm N i,smul_comm N j,kill,smul_zero,sub_self]
  refine ⟨s,hcard,?_,hne,hcard.ge,hR,fun v => both (.inl v),fun v => both (.inr v)⟩
  exact threeShiftFeesN7 hr hc' hm hC hu (hcard.trans (by rw [he])) hH hb
#print axioms threeShiftSparseFeesN7
end Q484.MixedSlots
