import Q484.SingleCrystal.WindowPrice
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Q484.SingleCrystal
set_option maxHeartbeats 3000000
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def WindowPricedRows (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (F : Set (FrameWord I J (2 * degreeBound p) → ℤ)) (m : ℕ) {n : ℕ}
    (y : Node I J n) (c : Node I J n → Cross I J ℂ) (c₀ z : Cross I J K) : Prop :=
  let k := 2 * degreeBound p
  let sub := equationSpace ℂ F
  let form := frameForm (coeff p)
  let jet := physicalJet k U c (gridValue p) y
  sub ⊓ LinearMap.ker form.toLinearMap < sub →
    ∀ v : Node I J n → FrameTensor I J k, (∀ i, v i ∈ sub) → (∀ i, form (v i) = 0) →
      (∀ i, ‖jet i - v i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        PricedEndpointRows (receivingJet p mp B c₀ z y =
          Q484.Readout.pureCoordinates k (jetDirection I J K)) sub form jet m

theorem WindowPricedRows.station {p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ}
    {mp : MarkIndex I J → K} {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {F : Set (FrameWord I J (2 * degreeBound p) → ℤ)} {m n : ℕ}
    {y : Node I J n} {c : Node I J n → Cross I J ℂ} {c₀ z : Cross I J K}
    (h : WindowPricedRows p mp B U F m y c c₀ z) :
    StationAt (equationSpace ℂ F) (frameForm (coeff p))
      (physicalJet (2 * degreeBound p) U c (gridValue p) y) m
      (receivingJet p mp B c₀ z y =
        Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection I J K)) := by
  intro lt v hv hz close
  exact (h lt v hv hz close).endpoint.rows

#print axioms WindowPricedRows.station
end Q484.JointCrystal
