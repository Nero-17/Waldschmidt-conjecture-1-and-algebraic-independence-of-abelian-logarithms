import JPackSevenGraphUnit

namespace Q484.PackSeven

theorem affinePointCoordinates1948 {K J S : Type*} [Field K] [CommRing S] [Algebra K S]
    (A : Ideal (MvPolynomial J K)) :
    Function.Injective (fun f : (MvPolynomial J K ⧸ A) →ₐ[K] S =>
      fun j => f (Ideal.Quotient.mk A (MvPolynomial.X j))) := by
  intro f g h
  have he : f.comp (Ideal.Quotient.mkₐ K A) = g.comp (Ideal.Quotient.mkₐ K A) := by
    apply MvPolynomial.algHom_ext
    intro j
    exact congrFun h j
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he p

theorem graphAffineFibre1948 {K R I J G : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddGroup G] (A : Ideal (MvPolynomial J K))
    (X Z : I → R) (d : J → R) (i r : I)
    (x y : G) (chart : Set G) (hy : y ∈ chart) (h0 : (0 : G) ∈ chart)
    (point : G → ((MvPolynomial J K ⧸ A) →ₐ[K] (R ⧸ Ideal.span (Set.range d))))
    (hpoint : Set.InjOn point chart)
    (hd : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range d)) (d j) =
      point y (Ideal.Quotient.mk A (MvPolynomial.X j)) -
      point 0 (Ideal.Quotient.mk A (MvPolynomial.X j)))
    (representative : G → I → R ⧸ Ideal.span (Set.range d))
    (a b : (R ⧸ Ideal.span (Set.range d))ˣ)
    (hx : ∀ t, Ideal.Quotient.mk (Ideal.span (Set.range d)) (X t) =
      ↑a * representative x t)
    (hz : ∀ t, Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z t) =
      ↑b * representative (x + y) t) :
    X i * Z r - X r * Z i ∈ Ideal.span (Set.range d) := by
  refine n7_graph_unit X Z d i r x y chart hy h0
    (fun z j => point z (Ideal.Quotient.mk A (MvPolynomial.X j))) ?_ hd
    representative a b hx hz
  intro u hu v hv huv
  apply hpoint hu hv
  apply affinePointCoordinates1948 (S := R ⧸ Ideal.span (Set.range d)) A
  exact huv

#print axioms affinePointCoordinates1948
#print axioms graphAffineFibre1948
end Q484.PackSeven
