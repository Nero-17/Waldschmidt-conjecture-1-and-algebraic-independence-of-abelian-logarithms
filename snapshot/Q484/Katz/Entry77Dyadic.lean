import Q484.SingleCrystal.WindowDyadicRows
namespace Q484.Katz
open Q484.JointCrystal Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Q484.SingleCrystal NumberField
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {I K : Type} [LinearOrder I] [Finite I] [IsEmpty I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def entry77Node (I : Type) [LinearOrder I] [IsEmpty I] (n : ℕ) :
    (Fin 5 → Fin n) ≃ Node I (PairIndex I) n where
  toFun f := Sum.elim (Sum.elim (fun i => isEmptyElim i.1) (fun j => isEmptyElim j.val.1)) f
  invFun y i := y (.inr i)
  left_inv _ := rfl
  right_inv y := by
    funext i
    rcases i with (i|j)|a
    · exact isEmptyElim i.1
    · exact isEmptyElim j.val.1
    · rfl

theorem entry77Dyadic {Base : Type} [Field Base] [NumberField Base]
    {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] {power ef ep en nv cap : ℕ} {β C D₀ cost : ℝ} {q : ℕ}
    {p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ}
    {mp : MarkIndex I J → K} {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {F : Set (FrameWord I J (2 * degreeBound p) → ℤ)} {m : ℕ} {n : ℕ}
    {y : Node I J n} {c : Node I J n → Cross I J ℂ} {c₀ z : Cross I J K} :
    WindowDyadicRows prime place power ef ep en nv cap β C D₀ cost q p mp B U F m y c c₀ z ↔
    let k := 2 * degreeBound p
    let sub := equationSpace ℂ F
    let form := frameForm (coeff p)
    let e := entry77Node I n
    let jet := transformedSample (fun _ => 1) (gridValue p) (gridVector k U) y
    sub ⊓ LinearMap.ker form.toLinearMap < sub →
      ∀ v : (Fin 5 → Fin n) → FrameTensor I J k, (∀ i, v i ∈ sub) → (∀ i, form (v i) = 0) →
      (∀ i, ‖jet (e i) - v i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      DyadicEndpointInput prime place power ef ep en nv cap β C D₀ cost q m
        (receivingJet p 0 B 0 0 y = Q484.Readout.pureCoordinates k (jetDirection I J K)) := by
  haveI : IsEmpty J := ⟨fun j => isEmptyElim j.val.1⟩
  have hm : mp = 0 := Subsingleton.elim _ _
  have hc : c₀ = 0 := Subsingleton.elim _ _
  have hz : z = 0 := Subsingleton.elim _ _
  rw [hm, hc, hz]
  have hj (i : Node I J n) := physicalJet_eq (2 * degreeBound p) U c (gridValue p) y i
    (jetMatrix_det _ _ _ (fiveShears_det _))
  let e := entry77Node I n
  unfold WindowDyadicRows
  dsimp only
  constructor
  · intro h lt v hv he near
    refine h lt (fun i => v (e.symm i)) (fun i => hv _) (fun i => he _) ?_
    intro i
    rw [hj]
    have hi := near (e.symm i)
    rw [e.apply_symm_apply] at hi
    exact hi
  · intro h lt v hv he near
    refine h lt (fun i => v (e i)) (fun i => hv _) (fun i => he _) ?_
    intro i
    rw [← hj]
    exact near (e i)

#print axioms entry77Dyadic
end
end Q484.Katz
