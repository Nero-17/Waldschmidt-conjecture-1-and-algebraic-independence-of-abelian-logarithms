import Q484.Corpet25.Model
namespace Q484.Main
variable {R L : Type*} [CommRing R] [NormedField L] [IsUltrametricDist L]
theorem JPGeoIdealNorm_bound (ev : R →+* L)
    (hev : ∀ b : R, ‖ev b‖ ≤ 1) (s : Finset R)
    (C : ℝ) (hC : 0 ≤ C) (hs : ∀ g ∈ s, ‖ev g‖ ≤ C)
    {x : R} (hx : x ∈ Ideal.span (↑s : Set R)) :
    ‖ev x‖ ≤ C := by
  change x ∈ Submodule.span R (↑s : Set R) at hx
  induction hx using Submodule.span_induction with
  | mem g hg => exact hs g hg
  | zero => simpa using hC
  | add a b _ _ ha hb =>
    rw [map_add]
    have h := IsUltrametricDist.dist_triangle_max (ev a + ev b) (ev b) 0
    rw [dist_zero_right, dist_eq_norm, add_sub_cancel_right, dist_zero_right] at h
    exact h.trans (max_le ha hb)
  | smul a b _ hb =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hev a)).trans hb

theorem JPGeoIdealNorm_sup_le (ev : R →+* L)
    (hev : ∀ b : R, ‖ev b‖ ≤ 1)
    (s t : Finset R) (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : Ideal.span (↑s : Set R) ≤ Ideal.span (↑t : Set R)) :
    s.sup' hs (fun g => ‖ev g‖) ≤ t.sup' ht (fun g => ‖ev g‖) := by
  obtain ⟨b, hb⟩ := ht
  apply Finset.sup'_le
  intro g hg
  exact JPGeoIdealNorm_bound ev hev t _
    ((norm_nonneg (ev b)).trans (Finset.le_sup' (fun z => ‖ev z‖) hb))
    (fun z hz => Finset.le_sup' (fun y => ‖ev y‖) hz)
    (hst (Ideal.subset_span (show g ∈ (↑s : Set R) from hg)))

theorem JPGeoIdealNorm (ev : R →+* L)
    (hev : ∀ b : R, ‖ev b‖ ≤ 1)
    (s t : Finset R) (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : Ideal.span (↑s : Set R) = Ideal.span (↑t : Set R)) :
    s.sup' hs (fun g => ‖ev g‖) = t.sup' ht (fun g => ‖ev g‖) :=
  le_antisymm (JPGeoIdealNorm_sup_le ev hev s t hs ht hst.le)
    (JPGeoIdealNorm_sup_le ev hev t s ht hs hst.ge)
end Q484.Main
