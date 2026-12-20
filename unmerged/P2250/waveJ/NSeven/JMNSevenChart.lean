import Mathlib

namespace Q484.Curve

theorem n7_hit_coordinate_ratio_ne_zero
    {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    (hit : K →ₐ[F] L) (D : Derivation F K K) (t u : K)
    (ht : D t = 1) (hu : D u ≠ 0) :
    hit (D u / D t) ≠ 0 ∧ hit (D t / D u) ≠ 0 ∧
      hit (D u / D t) * hit (D t / D u) = 1 := by
  have h : hit (D u) ≠ 0 := by
    intro he
    exact hu (hit.injective (he.trans (map_zero hit).symm))
  rw [ht, div_one, map_div₀, map_one, one_div]
  exact ⟨h, inv_ne_zero h, mul_inv_cancel₀ h⟩

theorem n7_hit_chart_fraction_ne_zero
    {F S L : Type*} [Field F] [CommRing S] [Field L] [Algebra F S] [Algebra F L]
    (x : S →ₐ[F] L) (hx : Function.Injective x) (a b : S)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    x a / x b ≠ 0 := by
  apply div_ne_zero
  · exact fun h => ha (hx (h.trans (map_zero x).symm))
  · exact fun h => hb (hx (h.trans (map_zero x).symm))

end Q484.Curve
