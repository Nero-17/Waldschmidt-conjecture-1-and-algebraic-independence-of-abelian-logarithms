import Mathlib

namespace Q484.PackSeven

theorem n7_graph_fibre {R I J : Type*} [CommRing R]
    (X Z : I → R) (d : J → R) (i r : I)
    (h : ∃ u : R ⧸ Ideal.span (Set.range d), ∀ t,
      Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z t) =
        u * Ideal.Quotient.mk (Ideal.span (Set.range d)) (X t)) :
    X i * Z r - X r * Z i ∈ Ideal.span (Set.range d) := by
  obtain ⟨u, hu⟩ := h
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  rw [map_sub, map_mul, map_mul, hu r, hu i]
  ring

-- The two chart units may be normalized at different indices.
theorem n7_graph_fibre_chart_units {R I : Type*} [CommRing R]
    (X Z : I → R) (a b : I) (s t : Rˣ)
    (hs : X a = (s : R)) (ht : X b = (t : R))
    (ha : ∀ k, Z k * X a = Z a * X k)
    (hb : ∀ k, Z k * X b = Z b * X k) :
    ∃ u : R, u = Z a * (↑(s⁻¹) : R) ∧ u = Z b * (↑(t⁻¹) : R) ∧
      ∀ k, Z k = u * X k := by
  have hscale (k : I) : Z k = Z a * (↑(s⁻¹) : R) * X k := by
    calc
      Z k = Z k * X a * (↑(s⁻¹) : R) := by
        rw [hs, mul_assoc, Units.mul_inv, mul_one]
      _ = Z a * X k * (↑(s⁻¹) : R) := by rw [ha k]
      _ = _ := mul_right_comm _ _ _
  refine ⟨Z a * (↑(s⁻¹) : R), rfl, ?_, hscale⟩
  calc
    Z a * (↑(s⁻¹) : R) =
        Z a * X b * (↑(t⁻¹) : R) * (↑(s⁻¹) : R) := by
      rw [ht, mul_assoc (Z a) (t : R), Units.mul_inv, mul_one]
    _ = Z b * X a * (↑(t⁻¹) : R) * (↑(s⁻¹) : R) := by rw [hb a]
    _ = Z b * (↑(t⁻¹) : R) := by
      rw [mul_right_comm (Z b * X a), hs, mul_assoc (Z b) (s : R),
        Units.mul_inv, mul_one]

end Q484.PackSeven
