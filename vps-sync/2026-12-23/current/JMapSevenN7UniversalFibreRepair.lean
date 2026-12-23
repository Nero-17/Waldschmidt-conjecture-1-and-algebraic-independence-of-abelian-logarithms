import JGraphFixedExpansion1953
namespace Q484.PackSeven

theorem n7_repaired_fibre_fixed_expansion {K H I J : Type*} [Field K] [Fintype H] [Fintype J]
    (A : Ideal (MvPolynomial J K)) (B : Ideal (MvPolynomial H K))
    (f g : (MvPolynomial J K ⧸ A) →ₐ[K] (MvPolynomial H K ⧸ B))
    (X Z : I → MvPolynomial H K ⧸ B) (i r : I) :
    let d := fun j => f (Ideal.Quotient.mk A (MvPolynomial.X j)) -
      g (Ideal.Quotient.mk A (MvPolynomial.X j))
    let q := Ideal.Quotient.mkₐ K (Ideal.span (Set.range d))
    ∀ (rep : ((MvPolynomial J K ⧸ A) →ₐ[K]
          ((MvPolynomial H K ⧸ B) ⧸ Ideal.span (Set.range d))) →
          I → (MvPolynomial H K ⧸ B) ⧸ Ideal.span (Set.range d))
      (a b : ((MvPolynomial H K ⧸ B) ⧸ Ideal.span (Set.range d))ˣ),
      (∀ k, q (X k) = ↑a * rep (q.comp g) k) →
      (∀ k, q (Z k) = ↑b * rep (q.comp f) k) →
      q.comp f = q.comp g ∧ X i * Z r - X r * Z i ∈ Ideal.span (Set.range d) ∧
      ∃ P : J → MvPolynomial H K, ∀ (L : Type*) [Field L] [Algebra K L]
        (F : (MvPolynomial H K ⧸ B) →ₐ[K] L),
        F (X i * Z r - X r * Z i) = ∑ j, MvPolynomial.aeval
          (fun h : H => F (Ideal.Quotient.mk B (MvPolynomial.X h))) (P j) * F (d j) := by
  intro d q rep a b hx hz
  exact ⟨universalFibreEquality1951 A f g,
    universalFibreMinor1951 A f g X Z i r rep a b hx hz,
    graphFixedExpansion1953 A B f g X Z i r rep a b hx hz⟩

#print axioms n7_repaired_fibre_fixed_expansion
end Q484.PackSeven
