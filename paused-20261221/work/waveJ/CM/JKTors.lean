import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

noncomputable def cm_split_torsion_equiv
    {K E Q : Type*} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (n : ℕ) (ι : K →+ E) (π : E →+ Q) (s : Q →+ E)
    (inj : Function.Injective ι)
    (kernel : ∀ x, π x = 0 ↔ ∃ k, ι k = x)
    (section_eq : ∀ q, π (s q) = q) :
    {x : E // n • x = 0} ≃
      ({q : Q // n • q = 0} × {k : K // n • k = 0}) := by
  let combine : ({q : Q // n • q = 0} × {k : K // n • k = 0}) →
      {x : E // n • x = 0} := fun z =>
    ⟨s z.1.val + ι z.2.val, by
      rw [smul_add, ← map_nsmul, ← map_nsmul, z.1.property, z.2.property,
        map_zero, map_zero, zero_add]⟩
  refine (Equiv.ofBijective combine ⟨?_, ?_⟩).symm
  · rintro ⟨q, k⟩ ⟨r, l⟩ h
    have e : s q.val + ι k.val = s r.val + ι l.val :=
      congrArg Subtype.val h
    have zero (a : K) : π (ι a) = 0 := (kernel _).mpr ⟨a, rfl⟩
    have eq := congrArg π e
    rw [map_add, map_add, section_eq, section_eq, zero, zero, add_zero, add_zero] at eq
    have qr : q = r := Subtype.ext eq
    subst r
    exact Prod.ext rfl (Subtype.ext (inj (add_left_cancel e)))
  · intro x
    have qtors : n • π x.val = 0 := by rw [← map_nsmul, x.property, map_zero]
    obtain ⟨k, hk⟩ := (kernel (x.val - s (π x.val))).mp
      (by rw [map_sub, section_eq, sub_self])
    have ktors : n • k = 0 := by
      apply inj
      rw [map_nsmul, hk, smul_sub, x.property, ← map_nsmul, qtors,
        map_zero, map_zero, sub_self]
    refine ⟨(⟨π x.val, qtors⟩, ⟨k, ktors⟩), Subtype.ext ?_⟩
    change s (π x.val) + ι k = x.val
    rw [hk, add_comm, sub_add_cancel]

end Q484.JointCrystal
