import Q484.Tensor.ActualCost
import Q484.HeightGrid.NodesCost
import Q484.Smooth.Principal
import Q484.Smooth.StationDen
import Q484.Local.EnvelopeIdeal
namespace Q484.HeightGrid
open NumberField Module Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Q484.Smooth Q484.Tensor
open scoped NumberField
variable {F S : Type} [Field F] [NumberField F]

theorem cm_clear_eval {n L : ℕ} {p : MvPolynomial S F} (h : clearsGrid n p)
    (u : S → Fin L) :
    IdealClears (Ideal.span {(n : 𝓞 F)}) (eval (fun i => gridNode F (u i)) p) := by
  obtain ⟨y,hy⟩ := h.eval_node u
  apply idealClears_natCast
  rw [hy]
  exact y.property

variable {U V I J : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1200000 in
theorem cm_ideal_disc (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (q t d : ℕ)
    (htpos : 0 < t) (poly : U → V → Word I J r → MvPolynomial (MarkParam I J) F)
    (node : MarkParam I J → Fin (t*d+1))
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G
      (eval (fun k => gridNode F (node k)) (contract row col r f a (poly i j))))
    (cost : ℝ)
    (budget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost) :
    ∀ ht : ∃ j, markedPaths row col r f a t d poly node j ≠ 0,
      discCost (shiftFraction q (markedPaths row col r f a t d poly node) ht) ≤ cost := by
  intro ht
  let T := fun j : U × V => eval (fun i => gridNode F (node i))
    (contract row col r f a (poly j.1 j.2))
  by_cases hT : ∃ j, T j ≠ 0
  · refine (power_discCost q t T (markedPaths row col r f a t d poly node)
      (fun j i => (j.1 i, j.2 i)) (fun _ => rfl) hT ht).trans ?_
    exact actualSingleCost G hG (Matrix.of fun i j => eval (fun k => gridNode F (node k))
      (contract row col r f a (poly i j))) clear q t cost budget hT
  · push Not at hT
    obtain ⟨j, hj⟩ := ht
    exfalso
    apply hj
    unfold markedPaths
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, htpos⟩ : Fin t))
      (hT (j.1 ⟨0, htpos⟩, j.2 ⟨0, htpos⟩))

end Q484.HeightGrid
