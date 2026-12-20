import Q484.MixedSlots.ThreeShiftSlotFeesN7
import Q484.MixedSlots.ThreeShiftSlotOrderN7
import Q484.MixedSlots.ThreeShiftSparseFeesN7
namespace Q484.MixedSlots
open Finset
open scoped Classical
attribute [local instance] jetAdditive
variable {m k d : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))

theorem threeShiftLocalHitN7 {B V W : Type} [Nonempty B]
    (slot : B → Fin 2 ↪ Fin d) {c : ℕ} {r C u H b : ℝ}
    (hN : ⌈r^31⌉₊^2 ≤ m^k)
    {L : Type} [Fintype L] (hc : Fintype.card L ≤ c)
    (proj : L → B)
    {E : V ⊕ W → L → Type} [∀ v l, AddCommGroup (E v l)]
    (read : ∀ v l, (Fin 2 → ZMod (m^k)) →+ E v l)
    (inj : ∀ v l, Function.Injective (read v l))
    (hit : ∀ v l, E v l → Prop)
    (sep : ∀ v l y z, hit v l y → hit v l z →
      (m^k) • (y-z) = 0 → y = z)
    (hr : 64 ≤ r) (hc' : (c : ℝ) ≤ r) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C) (hb : b ≤ (m:ℝ)*r^C) :
    let excluded := fun v => Finset.univ.filter fun y : G =>
      ∃ l, hit v l (read v l (threeShiftSlotProjN7 slot (proj l) y))
    let exc := fun v : V => excluded (.inl v)
    let bad := fun w : W => excluded (.inr w)
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    ∃ sample : Finset G, sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  intro excluded exc bad
  let test := fun v l (y : G) => hit v l (read v l (threeShiftSlotProjN7 slot (proj l) y))
  refine threeShiftSlotFeesN7 slot hN exc bad hc proj test ?_ ?_ hr hc' hm hC hu hH hb
  · intro v y hy
    cases v with
    | inl v => exact (Finset.mem_filter.mp hy).2
    | inr w => exact (Finset.mem_filter.mp hy).2
  · intro v l y z hy hz
    apply inj v l
    apply sep v l _ _ hy hz
    rw [← map_sub, ← map_nsmul]
    suffices h : (m^k) • (threeShiftSlotProjN7 slot (proj l) y - threeShiftSlotProjN7 slot (proj l) z) = 0 by
      rw [h,map_zero]
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),zero_mul]
    rfl

#print axioms threeShiftLocalHitN7
end Q484.MixedSlots
