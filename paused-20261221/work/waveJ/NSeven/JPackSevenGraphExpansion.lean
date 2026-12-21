import JPackSevenGraphIdealSum
import JPackSevenGraphRepresentatives

namespace Q484.PackSeven

theorem n7_graph_expansion {K L R I J : Type*}
    [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra K L]
    [Fintype I] [Fintype J] (X : I → R)
    (hX : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (d : J → R) (D : R) (hD : D ∈ Ideal.span (Set.range d)) :
    ∃ P : J → MvPolynomial I K, (D = ∑ j, MvPolynomial.aeval X (P j) * d j) ∧
      ∀ F : R →ₐ[K] L, F D = ∑ j, MvPolynomial.eval (fun i => F (X i))
        (MvPolynomial.map (algebraMap K L) (P j)) * F (d j) := by
  obtain ⟨b,hb,he⟩ := n7_graph_ideal_sum (L := L) d D hD
  obtain ⟨P,hP,hF⟩ := n7_fixed_polynomial_representatives (L := L) X hX b
  refine ⟨P,?_,?_⟩
  · simp only [hP]
    exact hb
  intro F
  have hm : (MvPolynomial.eval (fun i => F (X i))).comp
      (MvPolynomial.map (algebraMap K L)) =
      MvPolynomial.eval₂Hom (algebraMap K L) (fun i => F (X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  refine (he F.toRingHom).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  have eq := DFunLike.congr_fun hm (P j)
  exact congrArg (fun u : L => u * F (d j)) ((hF F j).trans eq.symm)

end Q484.PackSeven
