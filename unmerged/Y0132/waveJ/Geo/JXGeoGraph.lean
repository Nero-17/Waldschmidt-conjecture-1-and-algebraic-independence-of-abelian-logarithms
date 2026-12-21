import JUGeoCoord
import JVGeoFiber
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Main
theorem graph_aeval_specialize
    {L R σ : Type} [Field L] [CommRing R] [Algebra L R]
    (φ : R →ₐ[L] L) (u : σ → R) (P : MvPolynomial σ L) :
    φ (MvPolynomial.aeval u P) = MvPolynomial.eval (fun t => φ (u t)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp [hp]

theorem graph_translate_of_proportional
    {I K L σ ι R : Type} [Fintype I] [Fintype ι] [Field K] [NormedField L]
    [IsUltrametricDist L] [CommRing R] [Algebra L R]
    (i : I) {c : ℝ} (hc : 0 < c)
    (u : σ → R) (gen : Function.Surjective (MvPolynomial.aeval (R := L) u))
    (X Z : I → R) (A B : ι → R)
    (h : ∃ r : R ⧸ Ideal.span (Set.range fun k => A k - B k), ∀ k,
      Ideal.Quotient.mk (Ideal.span (Set.range fun t => A t - B t)) (Z k) =
        r * Ideal.Quotient.mk (Ideal.span (Set.range fun t => A t - B t)) (X k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : R →ₐ[L] L)
        (y w : Spec (.of L) ⟶ space I K),
      Normalized y (fun j => φ (X j)) →
      Normalized w (fun j => φ (Z j)) →
      c ≤ ‖φ (X i)‖ → (∀ l, ‖φ (u l)‖ ≤ 1) →
      (∀ k, ‖φ (A k) - φ (B k)‖ ≤ δ) →
      inChart w i ∧ ∀ z' : I → L, Normalized w z' → c ≤ ‖z' i‖ := by
  classical
  choose C graph using geo_minor_sum_of_proportional_fibre X Z A B h i
  choose P hP using fun j k => gen (C j k)
  obtain ⟨δ, positive, transfer⟩ := graph_ring_translate (K := K) Finset.univ P i hc X Z A B C graph
  refine ⟨δ, positive, ?_⟩
  intro φ y w hy hw hi hu close
  refine transfer φ.toRingHom (fun l => φ (u l)) y w hy hw hi hu (fun k _ => close k) ?_
  intro j k _
  change φ (C j k) = _
  rw [← hP j k, graph_aeval_specialize]
#print axioms graph_translate_of_proportional
end Q484.Main
