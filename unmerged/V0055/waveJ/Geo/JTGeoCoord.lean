import JSGeoGraphJoin

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart

namespace Q484.Main

noncomputable def graphCoordinateCoefficients {I L : Type} [DecidableEq I] [NormedField L]
    (i j k : I) : MvPolynomial I L :=
  (if k = i then MvPolynomial.X j else 0) -
    (if k = j then MvPolynomial.X i else 0)

theorem graph_coordinate_difference {I L : Type} [Fintype I] [DecidableEq I] [NormedField L]
    (x z : I → L) (i j : I) :
    x i * z j - x j * z i =
      ∑ k : I, MvPolynomial.eval x (graphCoordinateCoefficients i j k) *
        (x k - z k) := by
  have he (k : I) : MvPolynomial.eval x (graphCoordinateCoefficients i j k) * (x k - z k) =
      (if k = i then x j * (x k - z k) else 0) -
      (if k = j then x i * (x k - z k) else 0) := by
    by_cases h : k = i <;> by_cases g : k = j <;>
      simp only [graphCoordinateCoefficients, if_pos, if_neg, h, g, map_sub, map_zero,
        MvPolynomial.eval_X, sub_mul, zero_mul] <;> simp_all [graphCoordinateCoefficients, sub_mul]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem graph_coordinate_translate
    {I K L : Type} [Fintype I] [Field K] [NormedField L] [IsUltrametricDist L]
    (i : I) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y w : Spec (.of L) ⟶ space I K) (x z : I → L),
      Normalized y x → Normalized w z → c ≤ ‖x i‖ →
      (∀ j, ‖x j - z j‖ ≤ δ) →
      inChart w i ∧ ∀ z' : I → L, Normalized w z' → c ≤ ‖z' i‖ := by
  classical
  obtain ⟨δ, positive, transfer⟩ :=
    graph_polynomial_translate (K := K) (L := L) Finset.univ
      (graphCoordinateCoefficients i) i hc
  refine ⟨δ, positive, ?_⟩
  intro y w x z hy hw hi close
  refine transfer y w x z x x z hy hw hi hy.bound (fun k _ => close k) ?_
  exact graph_coordinate_difference x z i

end Q484.Main
