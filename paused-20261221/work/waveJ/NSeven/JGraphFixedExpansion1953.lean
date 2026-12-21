import JGraphUniversalFibre1951
import JPackSevenGraphExpansion
import JPackSevenGraphGeneration

namespace Q484.PackSeven

theorem graphFixedExpansion1953 {K H I J : Type*} [Field K] [Fintype H] [Fintype J]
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
      ∃ P : J → MvPolynomial H K, ∀ (L : Type*) [Field L] [Algebra K L]
        (F : (MvPolynomial H K ⧸ B) →ₐ[K] L),
        F (X i * Z r - X r * Z i) = ∑ j, MvPolynomial.aeval
          (fun h : H => F (Ideal.Quotient.mk B (MvPolynomial.X h))) (P j) * F (d j) := by
  intro d q rep a b hx hz
  obtain ⟨P, hP, _⟩ := n7_graph_expansion (K := K) (L := K)
    (fun h : H => Ideal.Quotient.mk B (MvPolynomial.X h)) (n7_graph_generation B)
    d _ (universalFibreMinor1951 A f g X Z i r rep a b hx hz)
  refine ⟨P, ?_⟩
  intro L _ _ F
  have he : F.comp (MvPolynomial.aeval (R := K)
      (fun h : H => Ideal.Quotient.mk B (MvPolynomial.X h))) =
      MvPolynomial.aeval (R := K) (fun h : H => F (Ideal.Quotient.mk B (MvPolynomial.X h))) := by
    apply MvPolynomial.algHom_ext
    intro h
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [hP, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  exact congrArg (fun z => z * F (d j)) (DFunLike.congr_fun he (P j))

#print axioms graphFixedExpansion1953
end Q484.PackSeven
