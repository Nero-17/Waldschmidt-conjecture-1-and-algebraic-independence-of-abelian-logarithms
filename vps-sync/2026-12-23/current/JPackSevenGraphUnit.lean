import JPackSevenGraphFibre

namespace Q484.PackSeven

theorem n7_graph_unit {R I J G : Type*} [CommRing R] [AddGroup G]
    (X Z : I → R) (d : J → R) (i r : I)
    (x y : G) (chart : Set G) (hy : y ∈ chart) (h0 : (0 : G) ∈ chart)
    (coord : G → J → R ⧸ Ideal.span (Set.range d))
    (hinj : Set.InjOn coord chart)
    (hd : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range d)) (d j) =
      coord y j - coord 0 j)
    (representative : G → I → R ⧸ Ideal.span (Set.range d))
    (a b : (R ⧸ Ideal.span (Set.range d))ˣ)
    (hx : ∀ t, Ideal.Quotient.mk (Ideal.span (Set.range d)) (X t) =
      ↑a * representative x t)
    (hz : ∀ t, Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z t) =
      ↑b * representative (x + y) t) :
    X i * Z r - X r * Z i ∈ Ideal.span (Set.range d) := by
  have hzero : y = 0 := by
    apply hinj hy h0
    funext j
    apply sub_eq_zero.mp
    rw [← hd j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self j))
  apply n7_graph_fibre X Z d i r
  refine ⟨(↑b : R ⧸ Ideal.span (Set.range d)) * ↑(a⁻¹), ?_⟩
  intro t
  rw [hz t, hx t, hzero, add_zero, mul_assoc, ← mul_assoc (↑(a⁻¹) :
    R ⧸ Ideal.span (Set.range d)) (↑a) _, Units.inv_mul, one_mul]

end Q484.PackSeven
