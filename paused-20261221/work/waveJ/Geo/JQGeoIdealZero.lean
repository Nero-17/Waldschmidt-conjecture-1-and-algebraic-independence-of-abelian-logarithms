import JPGeoIdealNorm
namespace Q484.Main
variable {R L : Type*} [CommRing R] [NormedField L] [IsUltrametricDist L]
theorem JQGeoIdealNorm_sup_lt_iff_span (ev : R →+* L)
    (hev : ∀ b : R, ‖ev b‖ ≤ 1)
    (s : Finset R) (hs : s.Nonempty) (δ : ℝ) :
    s.sup' hs (fun g => ‖ev g‖) < δ ↔
      ∀ g ∈ Ideal.span (↑s : Set R), ‖ev g‖ < δ := by
  constructor
  · intro h g hg
    obtain ⟨b, hb⟩ := hs
    exact lt_of_le_of_lt
      (JPGeoIdealNorm_bound ev hev s _
        ((norm_nonneg (ev b)).trans (Finset.le_sup' (fun z => ‖ev z‖) hb))
        (fun z hz => Finset.le_sup' (fun y => ‖ev y‖) hz) hg) h
  · intro h
    obtain ⟨g, hg, he⟩ := Finset.exists_max_image s (fun z => ‖ev z‖) hs
    refine lt_of_le_of_lt (b := ‖ev g‖) ?_ ?_
    · apply Finset.sup'_le
      exact he
    exact h g (Ideal.subset_span (show g ∈ (↑s : Set R) from hg))

theorem JQGeoIdealNorm_sup_eq_zero_iff_span (ev : R →+* L)
    (hev : ∀ b : R, ‖ev b‖ ≤ 1)
    (s : Finset R) (hs : s.Nonempty) :
    s.sup' hs (fun g => ‖ev g‖) = 0 ↔
      ∀ g ∈ Ideal.span (↑s : Set R), ev g = 0 := by
  constructor
  · intro h g hg
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply JPGeoIdealNorm_bound ev hev s 0 le_rfl _ hg
    intro z hz
    exact (Finset.le_sup' (fun y => ‖ev y‖) hz).trans h.le
  · intro h
    apply le_antisymm
    · apply Finset.sup'_le
      intro g hg
      rw [h g (Ideal.subset_span (show g ∈ (↑s : Set R) from hg)), norm_zero]
    · obtain ⟨b, hb⟩ := hs
      exact (norm_nonneg (ev b)).trans (Finset.le_sup' (fun z => ‖ev z‖) hb)
end Q484.Main
