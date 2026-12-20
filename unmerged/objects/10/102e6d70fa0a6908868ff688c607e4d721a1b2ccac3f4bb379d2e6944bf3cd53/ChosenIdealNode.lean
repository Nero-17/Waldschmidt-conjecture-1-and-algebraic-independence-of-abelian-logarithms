import Q484.HeightFull.ChosenIdealClear
import Q484.SignedFull.DirectMarkedFamilyIdealNode
import Q484.SignedFull.MarkedFamilyNorm
import Q484.HeightGrid.NodesFixed

namespace Q484.HeightGrid
open NumberField Module Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Q484.Smooth Q484.Tensor Q484.Height
open scoped NumberField Classical
variable {F I J V X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem gridIdealClear.eval_node {D : Ideal (𝓞 F)} {p : MvPolynomial (MarkParam I J) F}
    (h : gridIdealClear D p) {L : ℕ} (x : MarkParam I J → Fin L) :
    IdealClears D (eval (fun k => gridNode F (x k)) p) := by
  simpa only [rename_id,AlgHom.id_apply] using Direct.cm_direct_ideal_node p D h x

theorem gridIdealReceive (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {L : ℕ} (places : Finset V)
    (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (D : Ideal (𝓞 F)) (hD : D ≠ ⊥) {cost : ℝ} (hcost : normalizedLogNorm D ≤ cost)
    (clear : ∀ v ∈ places, ∀ i j w, gridIdealClear D (P v i j w)) :
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧
      (∀ v ∈ places, ∀ node : MarkParam I J → Fin L,
        ∀ i j, IdealClears G (eval (fun k => gridNode F (node k)) (contract row col r f a (P v i j)))) ∧
      Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ) ≤
        cost / Real.log 2 + Real.logb 2 (gridDenominator row col r f a : ℝ) := by
  let b := gridDenominator row col r f a
  have hb : 0 < b := (fixed_grid_denominator row col r f a).choose_spec.1
  have fixed := (fixed_grid_denominator row col r f a).choose_spec.2 F
  have h := cm_norm_budget D hD (n:=1) (by decide) hb hcost
  simp only [Nat.cast_one,Ideal.span_singleton_one,Ideal.one_eq_top,Ideal.mul_top,one_mul] at h
  refine ⟨D * Ideal.span {(b : 𝓞 F)},h.1,?_,h.2⟩
  intro v hv node i j
  unfold contract
  rw [map_sum]
  refine IdealClears.sum fun w _ => ?_
  rw [map_mul]
  exact (clear v hv i j w).eval_node node |>.mul (cm_clear_eval (fixed w) node)

#print axioms gridIdealReceive
end Q484.HeightGrid
