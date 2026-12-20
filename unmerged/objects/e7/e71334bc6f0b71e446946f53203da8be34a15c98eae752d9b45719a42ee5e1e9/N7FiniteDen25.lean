import Q484.HeightFull.N7BaseFinite24

namespace Q484.HeightFull
open NumberField
open scoped NumberField

theorem n7FiniteDen25 {F U I : Type} [Field F] [NumberField F]
    {d J : ℕ} (baseJet : U → I → (Fin d → ℕ) → F)
    (bad : FinitePlace F → Finset I) (c : ℕ) (hc : 0 < c)
    (clear : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      ∀ a : 𝓞 F, a ∈ Ideal.span {(c : 𝓞 F)} →
        ∃ b : 𝓞 F, algebraMap (𝓞 F) F a * baseJet u i k = (b : F)) :
    ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (baseJet u i k) ≤ (l (c : F))⁻¹ := by
  have pos (l : FinitePlace F) : 0 < l (c : F) :=
    lt_of_le_of_ne (NonnegHomClass.apply_nonneg l _)
      (Ne.symm ((map_ne_zero l).mpr (Nat.cast_ne_zero.mpr hc.ne')))
  refine n7BaseFinite24 (J := J) baseJet bad (fun l => (l (c : F))⁻¹)
    (fun _ _ => (c : F)) ?_ (fun l _ _ => pos l) ?_
  · intro l u i hi k hk
    obtain ⟨b,hb⟩ := clear l u i hi k hk c (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hb
    rw [hb]
    exact b.property
  · intro l i hi
    exact (mul_inv_cancel₀ (pos l).ne').symm.le

#print axioms n7FiniteDen25
end Q484.HeightFull
