import Q484.JointCrystal.Entry75PeriodZeta

namespace Q484.JointCrystal

theorem entry75ExpDerivative {G : Type*} [AddCommGroup G]
    (exp : ℂ →+ G) (Λ : ℤ × ℤ →+ ℂ)
    (exactness : ∀ z, exp z = 0 ↔ ∃ x, Λ x = z)
    (pp : PeriodPair) (periods : Set.range Λ = (pp.lattice : Set ℂ))
    (fc : G →+ G) (h : ℂ → ℂ) (h0 : h 0 = 0)
    (lift : ∀ z, exp (h z) = fc (exp z)) (cont : Continuous h)
    (t : ℂ) (hd : HasDerivAt h t 0) : ∀ z, HasDerivAt h t z := by
  intro z
  let δ : ℂ → pp.lattice := fun x => ⟨h (x+z) - (h x + h z), by
    change _ ∈ (pp.lattice : Set ℂ)
    rw [← periods]
    apply (exactness _).mp
    rw [map_sub, map_add, lift, lift, lift, map_add, map_add, sub_self]⟩
  have hc : Continuous δ :=
    ((cont.comp (continuous_id'.add continuous_const)).sub
      (cont.add continuous_const)).subtype_mk _
  have add (x : ℂ) : h (x+z) = h x + h z := by
    have eq : δ x = δ 0 := (isPreconnected_range hc).subsingleton
      (Set.mem_range_self x) (Set.mem_range_self 0)
    apply sub_eq_zero.mp
    simpa [δ,h0] using congrArg Subtype.val eq
  have hx : HasDerivAt h t (z-z) := by simpa using hd
  have he := (hx.comp (h := fun x : ℂ => x - z) z
    ((hasDerivAt_id' z).sub_const z)).add_const (h z)
  rw [mul_one] at he
  have eq : (fun x => h (x-z) + h z) = h := by
    funext x
    rw [← add, sub_add_cancel]
  rw [← eq]
  exact he

#print axioms entry75ExpDerivative
end Q484.JointCrystal
