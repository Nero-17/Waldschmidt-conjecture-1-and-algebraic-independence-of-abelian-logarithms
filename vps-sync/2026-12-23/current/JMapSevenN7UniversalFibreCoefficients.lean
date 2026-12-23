import JPackSevenGraphGeneration
import JPackSevenGraphExpansion

namespace Q484.PackSeven

theorem n7_map_coeff {K R H : Type*} [Field K] [CommRing R] [Algebra K R]
    (x : H → R) (P : MvPolynomial H K)
    {F : Type*} [Field F] [Algebra K F] (φ : R →ₐ[K] F) :
    φ (MvPolynomial.aeval x P) =
      MvPolynomial.eval (fun t => φ (x t)) (MvPolynomial.map (algebraMap K F) P) := by
  have he : φ.comp (MvPolynomial.aeval (R := K) x) =
      MvPolynomial.aeval (R := K) (fun t => φ (x t)) := by
    apply MvPolynomial.algHom_ext
    intro t
    simp
  rw [MvPolynomial.eval_map]
  exact DFunLike.congr_fun he P

private theorem n7_cross_zero {R S I : Type*} [CommRing R] [CommRing S]
    (Q : R →+* S) (X Z : I → R) (i : I)
    (tr : ∀ k, Q (Z i) * Q (X k) = Q (Z k)) (p q : I) :
    Q (X p * Z q - X q * Z p) = 0 := by
  rw [map_sub, map_mul, map_mul, ← tr p, ← tr q]
  ring

private theorem n7_cross_mem {R I : Type*} [CommRing R] (J : Ideal R)
    (X Z : I → R) (i : I)
    (tr : ∀ k, Ideal.Quotient.mk J (Z i) * Ideal.Quotient.mk J (X k) =
      Ideal.Quotient.mk J (Z k)) (p q : I) :
    X p * Z q - X q * Z p ∈ J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact n7_cross_zero (R := R) (S := R ⧸ J) (I := I)
    (Q := Ideal.Quotient.mk J) X Z i tr p q

/-- The given quotient relation kills every cross difference in the
scheme fibre. All representatives are fixed over K before evaluation. -/
theorem n7_expand_all {K H I : Type*} [Field K] [Fintype H] [Fintype I]
    (B : Ideal (MvPolynomial H K))
    (X Z d : I → MvPolynomial H K ⧸ B) (i : I)
    (tr : ∀ k, Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z i) *
      Ideal.Quotient.mk (Ideal.span (Set.range d)) (X k) =
      Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z k)) :
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let Δ := fun p q => X p * Z q - X q * Z p
    (∀ p q, Δ p q ∈ Ideal.span (Set.range d)) ∧
    ∃ P : I → I → I → MvPolynomial H K,
      (∀ p q, Δ p q = ∑ k, MvPolynomial.aeval coords (P p q k) * d k) ∧
      ∀ (F : Type*) [Field F] [Algebra K F] (φ : (MvPolynomial H K ⧸ B) →ₐ[K] F) (p q : I),
        φ (Δ p q) = ∑ k, MvPolynomial.eval (fun t => φ (coords t))
          (MvPolynomial.map (algebraMap K F) (P p q k)) * φ (d k) := by
  classical
  intro coords Δ
  have mem (p q : I) : Δ p q ∈ Ideal.span (Set.range d) := by
    exact n7_cross_mem (R := MvPolynomial H K ⧸ B) (I := I)
      (Ideal.span (Set.range d)) X Z i tr p q
  have rep (p q : I) : ∃ a : I → MvPolynomial H K,
      Δ p q = ∑ k, MvPolynomial.aeval coords (a k) * d k := by
    obtain ⟨a,ha,_⟩ := n7_graph_expansion (L := K) coords
      (n7_graph_generation B) d (Δ p q) (mem p q)
    exact ⟨a,ha⟩
  choose P hP using rep
  refine ⟨mem,P,hP,?_⟩
  intro F _ _ φ p q
  rw [hP p q, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul,n7_map_coeff]

#print axioms n7_map_coeff
#print axioms n7_expand_all
end Q484.PackSeven
