import JGraphAffinePoints1948

namespace Q484.PackSeven

theorem universalFibreEquality1951 {K J R : Type*} [Field K] [CommRing R] [Algebra K R]
    (A : Ideal (MvPolynomial J K)) (f g : (MvPolynomial J K ⧸ A) →ₐ[K] R) :
    let d := fun j => f (Ideal.Quotient.mk A (MvPolynomial.X j)) -
      g (Ideal.Quotient.mk A (MvPolynomial.X j))
    let q := Ideal.Quotient.mkₐ K (Ideal.span (Set.range d))
    q.comp f = q.comp g := by
  intro d q
  apply affinePointCoordinates1948 A
  funext j
  change q (f (Ideal.Quotient.mk A (MvPolynomial.X j))) = q (g (Ideal.Quotient.mk A (MvPolynomial.X j)))
  rw [← sub_eq_zero, ← map_sub]
  change Ideal.Quotient.mk (Ideal.span (Set.range d)) (d j) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))

theorem universalFibreMinor1951 {K J R I : Type*} [Field K] [CommRing R] [Algebra K R]
    (A : Ideal (MvPolynomial J K)) (f g : (MvPolynomial J K ⧸ A) →ₐ[K] R)
    (X Z : I → R) (i r : I) :
    let d := fun j => f (Ideal.Quotient.mk A (MvPolynomial.X j)) -
      g (Ideal.Quotient.mk A (MvPolynomial.X j))
    let q := Ideal.Quotient.mkₐ K (Ideal.span (Set.range d))
    ∀ (rep : ((MvPolynomial J K ⧸ A) →ₐ[K] (R ⧸ Ideal.span (Set.range d))) →
        I → R ⧸ Ideal.span (Set.range d))
      (a b : (R ⧸ Ideal.span (Set.range d))ˣ),
      (∀ k, q (X k) = ↑a * rep (q.comp g) k) →
      (∀ k, q (Z k) = ↑b * rep (q.comp f) k) →
      X i * Z r - X r * Z i ∈ Ideal.span (Set.range d) := by
  intro d q rep a b hx hz
  have he : q.comp f = q.comp g := universalFibreEquality1951 A f g
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (X i * Z r - X r * Z i) = 0
  rw [map_sub, map_mul, map_mul, hx i, hx r, hz r, hz i, he]
  ring

#print axioms universalFibreEquality1951
#print axioms universalFibreMinor1951
end Q484.PackSeven
