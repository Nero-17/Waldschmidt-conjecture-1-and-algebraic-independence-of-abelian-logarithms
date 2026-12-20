import Mathlib

namespace Q484.Unnumbered.DimTwo
variable {b N D M : ℕ}

def congruences (hb : 4 ≤ b) (hd : D ∣ N) (hm : M ∣ N) :
    (Fin b → ZMod N) →+ ZMod D × ZMod M where
  toFun x := (ZMod.castHom hd (ZMod D) (x ⟨3, by omega⟩),
    ZMod.castHom hm (ZMod M) (x ⟨2, by omega⟩))
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add] <;> rfl

def fourth (hb : 4 ≤ b) (hd : D ∣ N) :
    (Fin b → ZMod N) →+ ZMod D where
  toFun x := ZMod.castHom hd (ZMod D) (x ⟨3, by omega⟩)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add] <;> rfl

/-- Reduction of the two columns e₁ + H e₂ and e₃. -/
def columns (b N : ℕ) (H : ℤ) : (ZMod N × ZMod N) →+ (Fin b → ZMod N) where
  toFun z i := if i.val = 0 then z.1 else if i.val = 1 then H * z.1
    else if i.val = 2 then z.2 else 0
  map_zero' := by ext; simp
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add]
    split_ifs <;> simp

theorem joined (hb : 4 ≤ b) (hd : D ∣ N) (hm : M ∣ N) (H : ℤ) :
    (congruences hb hd hm).ker ⊔ (columns b N H).range = (fourth hb hd).ker := by
  apply le_antisymm
  · apply sup_le
    · intro x hx
      exact congrArg Prod.fst (show congruences hb hd hm x = 0 from hx)
    · rintro _ ⟨z, rfl⟩
      simp [AddMonoidHom.mem_ker, fourth, columns]
  · intro x hx
    let z : ZMod N × ZMod N := (0, x ⟨2, by omega⟩)
    apply AddSubgroup.mem_sup.mpr
    refine ⟨x - columns b N H z, ?_, columns b N H z, ⟨z, rfl⟩, sub_add_cancel _ _⟩
    change ZMod.castHom hd (ZMod D) (x ⟨3, by omega⟩) = 0 at hx
    simp [AddMonoidHom.mem_ker, congruences, columns, z]
    exact hx

/-- §2, lines 745–751. Take D = 2^j, M = 3^(j²), H = floor(D^(2/3)). -/
theorem indices [NeZero D] [NeZero M] (hb : 4 ≤ b) (hd : D ∣ N) (hm : M ∣ N)
    (H : ℤ) :
    (congruences hb hd hm).ker.index = D * M ∧
    ((congruences hb hd hm).ker ⊔ (columns b N H).range).index = D := by
  have hs : Function.Surjective (congruences hb hd hm) := by
    rintro ⟨u, v⟩
    refine ⟨fun i => if i.val = 3 then (u.val : ZMod N) else (v.val : ZMod N), ?_⟩
    change (ZMod.castHom hd (ZMod D) (u.val : ZMod N), ZMod.castHom hm (ZMod M) (v.val : ZMod N)) = (u,v)
    simp only [map_natCast, ZMod.natCast_zmod_val]
  have hf : Function.Surjective (fourth hb hd) := by
    intro u
    obtain ⟨x, hx⟩ := hs (u, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  rw [joined, AddSubgroup.index_ker, AddSubgroup.index_ker,
    (congruences hb hd hm).range_eq_top_of_surjective hs,
    (fourth hb hd).range_eq_top_of_surjective hf]
  simp [AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]

#print axioms indices
end Q484.Unnumbered.DimTwo
