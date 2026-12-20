import Q484.HeightFull.PureJetRightReceive
import Q484.Local.PlaceIndex

namespace Q484.Signed.Direct
open Q484.Local Q484.Division Q484.CompareFull NumberField IsDedekindDomain
theorem psiRowPrimes {I : Type} [Fintype I] (z : I → ℚ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (Base F : Type) [Field Base] [NumberField Base]
      [Field F] [NumberField F] [Algebra Base F]
      (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(q : ℤ)})] (v : ↥(receivingPlaces F place)),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∀ i, ‖σ (algebraMap ℚ F (z i))‖ ≤ R₀ := by
  refine ⟨max 1 ((Finset.univ.sup (fun i => (z i).den) : ℕ) : ℝ),le_max_left _ _,?_⟩
  intro Base F _ _ _ _ _ q _ place _ _ v σ i
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.le_sup (f := fun i => (z i).den) (Finset.mem_univ i)))
  apply naturalClearReceive q σ (z i).den_pos
  intro a ha
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨d * ((z i).num : 𝓞 F),?_⟩
  rw [map_mul,map_mul,map_natCast,map_intCast, show algebraMap ℚ F (z i) = (z i : F) by simp, Rat.cast_def]
  have h : ((z i).den : F) ≠ 0 := Nat.cast_ne_zero.mpr (z i).den_ne_zero
  field_simp

#print axioms psiRowPrimes
end Q484.Signed.Direct

