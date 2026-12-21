import JResumeGridExtension

namespace Q484.OneEquation
open MvPolynomial

theorem actualGridTensorExtension {L K Vars Place I J : Type} [Field L] [Field K]
    [Algebra L K] [Algebra L ℂ] [Algebra ℚ K] {sz : ℕ}
    (places : Finset Place) (grid : Place → Vars → Fin sz → ℤ)
    (count : Place → (Vars → Fin sz) → ℕ)
    (chosen : ∀ v i, Fin (count v i) → (K →ₐ[ℚ] ℂ))
    (hinj : ∀ v ∈ places, ∀ i, Function.Injective (chosen v i))
    (hext : ∀ v ∈ places, ∀ i j, ∀ x : L,
      chosen v i j (algebraMap L K x) = algebraMap L ℂ x)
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
  let reps := fun v i => Finset.univ.image (chosen v i)
  have hrep : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∀ x : L,
      φ (algebraMap L K x) = algebraMap L ℂ x := by
    intro v hv i φ hφ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hφ
    exact hext v hv i j
  refine ⟨reps, ?_, hrep, gridTensorExtension places grid reps hrep P w hw k target block⟩
  intro v hv i
  dsimp [reps]
  rw [Finset.card_image_of_injective _ (hinj v hv i), Finset.card_univ, Fintype.card_fin]

end Q484.OneEquation
