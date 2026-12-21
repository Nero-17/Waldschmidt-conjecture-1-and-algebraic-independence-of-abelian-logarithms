import JSHeightDehom

namespace Q484.Height.SegreChart
open MvPolynomial
variable {I : Type} (K : Type) [Field K] (a : I) [DecidableEq I]

-- TeX 840. Specialization at pivot one on the ordinary localization.
noncomputable def dehomAway :
    Localization.Away (X a : MvPolynomial I K) →+* MvPolynomial {i : I // i ≠ a} K :=
  IsLocalization.lift (M := Submonoid.powers (X a : MvPolynomial I K))
    (g := (dehom K a).toRingHom) (by
      intro s
      obtain ⟨n, hn⟩ := s.property
      change IsUnit (dehom K a s.val)
      rw [← hn, map_pow, dehom_pivot, one_pow]
      exact isUnit_one)

@[simp] theorem dehomAway_map (p : MvPolynomial I K) :
    dehomAway K a (algebraMap _ (Localization.Away (X a : MvPolynomial I K)) p) =
      dehom K a p := by
  unfold dehomAway
  rw [IsLocalization.lift_eq]
  <;> rfl

theorem dehomAway_inverse (u : Localization.Away (X a : MvPolynomial I K))
    (hu : algebraMap (MvPolynomial I K) _ (X a) * u = 1) :
    dehomAway K a u = 1 := by
  simpa only [map_mul, dehomAway_map, dehom_pivot, one_mul, map_one] using
    congrArg (dehomAway K a) hu

theorem dehomAway_ratio (i : {i : I // i ≠ a})
    (u : Localization.Away (X a : MvPolynomial I K))
    (hu : algebraMap (MvPolynomial I K) _ (X a) * u = 1) :
    dehomAway K a (algebraMap (MvPolynomial I K) _ (X i.val) * u) = X i := by
  rw [map_mul, dehomAway_map, dehom_nonpivot, dehomAway_inverse K a u hu, mul_one]

theorem dehomAway_surjective : Function.Surjective (dehomAway K a) := by
  intro p
  obtain ⟨q, hq⟩ := dehom_surjective K a p
  exact ⟨algebraMap _ (Localization.Away (X a : MvPolynomial I K)) q,
    (dehomAway_map K a q).trans hq⟩

end Q484.Height.SegreChart
