import JAllGrid
import JAllTensor

namespace Q484.OneEquation
open MvPolynomial

theorem gridTensorExtension {L K Vars Place I J : Type} [Field L] [Field K]
    [Algebra L K] [Algebra L ℂ] [Algebra ℚ K] {sz : ℕ}
    (places : Finset Place) (grid : Place → Vars → Fin sz → ℤ)
    (reps : Place → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
    (hext : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x)
    (P : I → MvPolynomial Vars L) (w : J → ℂ) (hw : w ≠ 0) (k : ℕ)
    (target : Place → (Vars → Fin sz) → I → ℂ)
    (block : ∀ v ∈ places, ∀ i j (a : Fin k → J),
      eval₂Hom (algebraMap L ℂ) (fun t => (grid v t (i t) : ℂ)) (P j) * (∏ t, w (a t)) =
      target v i j * (∏ t, w (a t))) :
    ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      (fun j => φ (eval (fun t => (grid v t (i t) : K))
        (MvPolynomial.map (algebraMap L K) (P j)))) = target v i := by
  intro v hv i φ hφ
  apply (shared_tensor_power_cancel
    (x := fun j => φ (eval (fun t => (grid v t (i t) : K))
      (MvPolynomial.map (algebraMap L K) (P j)))) (y := target v i) hw k).1.mp
  intro j a
  rw [allGrid_eval φ (hext v hv i φ hφ) (fun t => grid v t (i t)) (P j)]
  exact block v hv i j a

end Q484.OneEquation
