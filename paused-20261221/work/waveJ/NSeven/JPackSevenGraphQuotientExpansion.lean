import JPackSevenGraphGeneration
import JPackSevenGraphFibre
import JPackSevenGraphExpansion

namespace Q484.PackSeven

theorem n7_graph_quotient_expansion {K L H I J : Type*}
    [Field K] [Field L] [Algebra K L] [Fintype H] [Fintype J]
    (A : Ideal (MvPolynomial H K))
    (X Z : I → MvPolynomial H K ⧸ A) (d : J → MvPolynomial H K ⧸ A)
    (i r : I)
    (h : ∃ u : (MvPolynomial H K ⧸ A) ⧸ Ideal.span (Set.range d), ∀ t,
      Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z t) =
        u * Ideal.Quotient.mk (Ideal.span (Set.range d)) (X t)) :
    ∃ P : J → MvPolynomial H K,
      (X i * Z r - X r * Z i = ∑ j, MvPolynomial.aeval
        (fun t : H => Ideal.Quotient.mk A (MvPolynomial.X t)) (P j) * d j) ∧
      ∀ F : (MvPolynomial H K ⧸ A) →ₐ[K] L,
        F (X i * Z r - X r * Z i) = ∑ j, MvPolynomial.eval
          (fun t : H => F (Ideal.Quotient.mk A (MvPolynomial.X t)))
          (MvPolynomial.map (algebraMap K L) (P j)) * F (d j) := by
  exact n7_graph_expansion (K := K) (L := L)
    (fun t : H => Ideal.Quotient.mk A (MvPolynomial.X t))
    (n7_graph_generation A) d (X i * Z r - X r * Z i)
    (n7_graph_fibre X Z d i r h)

end Q484.PackSeven
