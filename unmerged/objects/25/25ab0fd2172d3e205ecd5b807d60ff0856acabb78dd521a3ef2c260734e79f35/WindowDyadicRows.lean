import Q484.SingleCrystal.DyadicEndpointInput
import Q484.SingleCrystal.WindowWaveRows
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Q484.SingleCrystal
set_option maxHeartbeats 3000000
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

open NumberField Filter
def WindowDyadicRows {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] (power ef ep en nv cap : ℕ) (β C D₀ cost : ℝ) (q : ℕ) (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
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
        DyadicEndpointInput prime place power ef ep en nv cap β C D₀ cost q m (receivingJet p mp B c₀ z y =
          Q484.Readout.pureCoordinates k (jetDirection I J K))


theorem WindowDyadicRows.toRaw {Base : Type} [Field Base] [NumberField Base]
    {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] {power ef ep en nv cap : ℕ} {β C D₀ cost : ℝ} {q : ℕ} {p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ}
    {mp : MarkIndex I J → K} {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {F : Set (FrameWord I J (2 * degreeBound p) → ℤ)} {m : ℕ} {n : ℕ}
    {y : Node I J n} {c : Node I J n → Cross I J ℂ} {c₀ z : Cross I J K}
    (h : WindowDyadicRows prime place power ef ep en nv cap β C D₀ cost q p mp B U F m y c c₀ z) :
    WindowRawRows prime place power ef ep en nv cap β C D₀ cost q p mp B U F m y c c₀ z := by
  intro lt v hv he near
  exact WindowWaveRows.toRaw (prime := prime) (place := place) (power := power) (ef := ef) (ep := ep)
    (en := en) (nv := nv) (cap := cap) (β := β) (C := C) (D₀ := D₀) (cost := cost)
    (q := q) (p := p) (mp := mp) (B := B) (U := U) (F := F) (m := m) (y := y) (c := c) (c₀ := c₀) (z := z)
    (fun l u a b d => DyadicEndpointInput.wave prime place power ef ep en nv cap β C D₀ cost q m _ (h l u a b d)) lt v hv he near
#print axioms WindowDyadicRows.toRaw
end Q484.JointCrystal
