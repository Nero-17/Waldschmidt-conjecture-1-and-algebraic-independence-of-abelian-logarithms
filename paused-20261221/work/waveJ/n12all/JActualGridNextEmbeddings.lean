import JActualGridExtension

namespace Q484.OneEquation
open MvPolynomial

theorem gridTensorOfEmbeddingCount {L K Vars Place I J : Type} [Field L] [Field K]
    [Algebra L K] [Algebra L ℂ] [Algebra ℚ K] [Algebra ℚ L] [IsScalarTower ℚ L K] [IsScalarTower ℚ L ℂ]
    [Fintype (K →ₐ[L] ℂ)] {sz : ℕ}
    (places : Finset Place) (grid : Place → Vars → Fin sz → ℤ)
    (count : Place → (Vars → Fin sz) → ℕ)
    (hcount : ∀ v i, count v i ≤ Fintype.card (K →ₐ[L] ℂ))
    (P : I → MvPolynomial Vars L) (w : J → ℂ) (hw : w ≠ 0) (k : ℕ)
    (target : Place → (Vars → Fin sz) → I → ℂ)
    (block : ∀ v ∈ places, ∀ i j (a : Fin k → J),
      eval₂Hom (algebraMap L ℂ) (fun t => (grid v t (i t) : ℂ)) (P j) * (∏ t, w (a t)) =
      target v i j * (∏ t, w (a t))) :
    ∃ reps : Place → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ i, (reps v i).card = count v i) ∧
      (∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∀ x : L,
        φ (algebraMap L K x) = algebraMap L ℂ x) ∧
      ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      (fun j => φ (eval (fun t => (grid v t (i t) : K))
        (MvPolynomial.map (algebraMap L K) (P j)))) = target v i := by
  classical
  let pick (v : Place) (i : Vars → Fin sz) (j : Fin (count v i)) :=
    (Fintype.equivFin (K →ₐ[L] ℂ)).symm (Fin.castLE (hcount v i) j)
  let chosen (v : Place) (i : Vars → Fin sz) (j : Fin (count v i)) :=
    (pick v i j).restrictScalars ℚ
  have hinj : ∀ v ∈ places, ∀ i, Function.Injective (chosen v i) := by
    intro v _ i j k hj
    have he : pick v i j = pick v i k := by
      ext x
      exact DFunLike.congr_fun hj x
    have hjk := (Fintype.equivFin (K →ₐ[L] ℂ)).symm.injective he
    have hval := congrArg (fun t : Fin (Fintype.card (K →ₐ[L] ℂ)) => t.val) hjk
    exact Fin.ext hval
  have hext : ∀ v ∈ places, ∀ i j, ∀ x : L,
      chosen v i j (algebraMap L K x) = algebraMap L ℂ x := by
    intro v _ i j x
    exact (pick v i j).commutes x
  exact actualGridTensorExtension places grid count chosen hinj hext P w hw k target block

end Q484.OneEquation
