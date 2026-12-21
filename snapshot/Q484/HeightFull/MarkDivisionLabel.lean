import Q484.HeightFull.GridSplitValues
namespace Q484.Height
variable {H C : Type} [AddCommGroup H] [AddCommGroup C] {N : ℕ} [NeZero N]
theorem markDivisionLabel (u : ℂ →+ C) (ι : H →+ C) (Λ : ℤ × ℤ →+ ℂ)
    (surj : Function.Surjective u) (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w)
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (hβ : ∀ v : ℤ × ℤ, ι (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val = u (Λ v / N))
    (P Y : H) (z : ℂ) (hp : u z = ι P) (hy : N • Y = P) :
    ∃ y : H, N • y = P ∧ ι y = u (z / N) := by
  obtain ⟨a,ha⟩ := surj (ι Y)
  obtain ⟨v,hv⟩ := (exactness (N • a - z)).mp (by
    rw [map_sub,map_nsmul,ha,← map_nsmul,hy,hp,sub_self])
  let b := β.symm ((v.1 : ZMod N),(v.2 : ZMod N))
  refine ⟨Y-b.val,by rw [smul_sub,hy,show N • b.val = 0 from b.property,sub_zero],?_⟩
  rw [map_sub,← ha,show ι b.val = u (Λ v / N) from hβ v,← map_sub,hv]
  congr 1
  rw [nsmul_eq_mul]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  <;> ring
#print axioms markDivisionLabel
end Q484.Height
