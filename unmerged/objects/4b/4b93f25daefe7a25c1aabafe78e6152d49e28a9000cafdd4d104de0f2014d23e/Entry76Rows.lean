import Q484.SingleCrystal.WindowDyadicRows
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Q484.SingleCrystal
set_option maxHeartbeats 3000000
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

open NumberField Filter

theorem WindowDyadicRows.toWave {Base : Type} [Field Base] [NumberField Base]
    {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] {power ef ep en nv cap : ℕ} {β C D₀ cost : ℝ} {q : ℕ} {p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ}
    {mp : MarkIndex I J → K} {B : Matrix (Fin 2) (Fin 2) K} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {F : Set (FrameWord I J (2 * degreeBound p) → ℤ)} {m : ℕ} {n : ℕ}
    {y : Node I J n} {c : Node I J n → Cross I J ℂ} {c₀ z : Cross I J K}
    (h : WindowDyadicRows prime place power ef ep en nv cap β C D₀ cost q p mp B U F m y c c₀ z) :
    WindowWaveRows prime place power ef ep en nv cap β C D₀ cost q p mp B U F m y c c₀ z := by
  intro lt v hv he near
  exact DyadicEndpointInput.wave prime place power ef ep en nv cap β C D₀ cost q m _
    (h lt v hv he near)
#print axioms WindowDyadicRows.toWave
end Q484.JointCrystal
