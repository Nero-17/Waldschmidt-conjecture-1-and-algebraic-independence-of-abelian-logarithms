import Q484.MixedSlots.ThreeShiftSlotOrderN7
import Q484.MixedSlots.ThreeShiftSparseFeesN7
namespace Q484.MixedSlots
open Finset
open scoped Classical
attribute [local instance] jetAdditive
variable {m k d : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))

theorem threeShiftSlotFeesN7 {B V W : Type} [Nonempty B]
    (slot : B → Fin 2 ↪ Fin d) {c : ℕ} {r C u H b : ℝ}
    (hN : ⌈r^31⌉₊^2 ≤ m^k)
    (exc : V → Finset G) (bad : W → Finset G)
    {L : Type} [Fintype L] (hc : Fintype.card L ≤ c)
    (proj : L → B) (hit : V ⊕ W → L → G → Prop)
    (cover : ∀ v z, z ∈ Sum.elim exc bad v → ∃ l, hit v l z)
    (sep : ∀ v l y z, hit v l y → hit v l z →
      threeShiftSlotProjN7 (m:=m) (k:=k) slot (proj l) y =
      threeShiftSlotProjN7 (m:=m) (k:=k) slot (proj l) z)
    (hr : 64 ≤ r) (hc' : (c : ℝ) ≤ r) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C) (hb : b ≤ (m:ℝ)*r^C) :
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    ∃ sample : Finset G, sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  have hp : 0 < ⌈r^31⌉₊ := Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < r) 31)
  obtain ⟨s,hs,hfees,hne,hsize,hR,hv,hw⟩ := threeShiftSparseFeesN7 (E := fun _ : B => Fin 2 → ZMod (m^k))
    (threeShiftSlotProjN7 (m:=m) (k:=k) slot)
    (Multiplicative.ofAdd (1 : Fin d → ZMod (m^k))) hp hN
    (threeShiftSlotOrderN7 (m:=m) (k:=k) slot) 0 (r^31) (Nat.le_ceil _)
    exc bad hc proj hit cover (fun v l y z hy hz _ => sep v l y z hy hz)
    hr hc' hm hC hu rfl hH hb
  refine ⟨s,hs,hfees,hne,hsize,hR,?_,?_⟩
  · intro l x
    refine le_trans (card_le_card ?_) (hv l x)
    intro y hy
    exact mem_filter.mpr (mem_filter.mp hy)
  · intro l x
    refine le_trans (card_le_card ?_) (hw l x)
    intro y hy
    exact mem_filter.mpr (mem_filter.mp hy)

#print axioms threeShiftSlotFeesN7
end Q484.MixedSlots

