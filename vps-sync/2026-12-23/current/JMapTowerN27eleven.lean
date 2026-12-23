import Q484.Katz.CpEleven

namespace Q484.Katz
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Lines 3255–3256 use Mohajer 7.7 (SB 3.7 and 3.10) for existence
and uniqueness only. SB 8.3 is applied after excluding both special values. -/
theorem n27eleven (D : ElevenFamily) (hs : D.slopeZero)
    (tr : D.transport) (sample : D.sampling)
    (example77 : ∃! j : ℚ_[11], mohaDisc D j)
    (sb83 : ∀ j, D.zeroAt j → j ≠ 0 → j ≠ 1728 →
      D.scalarEnd (shortG₂ j) (shortG₃ j)) :
    ∃! j : ℚ_[11], mohaDisc D j ∧ j ≠ 0 ∧ j ≠ 1728 ∧ Transcendental ℚ j := by
  have avoid (j : ℚ_[11]) (hj : mohaDisc D j) :
      algebraMap ℚ_[11] (PadicComplex 11) j ≠ 0 ∧
      algebraMap ℚ_[11] (PadicComplex 11) j ≠ 1728 := by
    obtain ⟨z,rfl⟩ := hj.1
    exact elevenAvoidsMap (PadicComplex 11) z
  obtain ⟨j,⟨hj,ht⟩,hu⟩ := eleven_unique D hs tr sample example77
    (fun x hx => sb83 _ hx.2 (avoid x hx).1 (avoid x hx).2)
  obtain ⟨h0,h1728⟩ := avoid j hj
  refine ⟨j,⟨hj,?_,?_,ht⟩,fun x hx => hu x ⟨hx.1,hx.2.2.2⟩⟩
  · intro h
    exact h0 (by rw [h,map_zero])
  · intro h
    exact h1728 (by rw [h,map_ofNat])

end Q484.Katz
