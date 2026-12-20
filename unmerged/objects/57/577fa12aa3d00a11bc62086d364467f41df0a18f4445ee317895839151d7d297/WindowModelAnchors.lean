import Q484.SingleCrystal.WindowModelBudget
import Q484.SingleCrystal.WindowPricedRows
import Q484.SingleCrystal.WindowPrice
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Q484.SingleCrystal
set_option maxHeartbeats 3000000
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

open NumberField Filter
def WindowModelRows {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] (U₀ ef ep en nv cap : ℕ) (β C D₀ : ℝ) (limit : ℝ) (q : ℕ) (localPrice : ℝ) (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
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
        ModelEndpointRows prime place U₀ ef ep en nv cap β C D₀ limit q localPrice (receivingJet p mp B c₀ z y =
          Q484.Readout.pureCoordinates k (jetDirection I J K)) sub form jet m


theorem windowModelAnchors {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {m degrees : ℕ → ℕ} (scale : PaperScale m degrees) {α a : ℝ}
    (hα : 0 < α) (ha : α < a) (cost : ℝ)
    {power : ℕ} (hpower : 0 < power) {β C D₀ : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ C) (hD : β+C+3 < D₀) (ef ep en nv cap : ℕ)
    (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (F : ℕ → Set (FrameWord I J (2 * degreeBound p) → ℤ))
    (w : FrameTensor I J (2 * degreeBound p))
    (anchor : MarkIndex I J ⊕ Fin 5 → ℕ) (b : ℕ) (j : ℕ → ℕ) (D : ℕ)
    (rows : ∀ᶠ r in atTop,
      prevBits b r (j r) ≤ (m r)^3 →
      ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
      ∀ h : ∀ i, anchor i < (m r)^D,
      ∃ (c : Node I J ((m r)^D) → Cross I J ℂ) (c₀ z : Cross I J K),
        WindowModelRows prime place (auxU power (m r)) ef ep en nv cap β C D₀ ((m r:ℝ) * smoothR (m r)^cost)
          (upperQ α (m r) (degrees r)) (precision ((a+α)/2) (m r) (degrees r) / 3)
          p mp B U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) :
    ∀ᶠ r in atTop, prevBits b r (j r) ≤ (m r)^3 →
      ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
      ∀ h : ∀ i, anchor i < (m r)^D,
      ∃ (c : Node I J ((m r)^D) → Cross I J ℂ) (c₀ z : Cross I J K),
        WindowPricedRows p mp B U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z := by
  filter_upwards [rows,modelEndpointPriced prime place scale hα ha cost hpower hβ hc hD ef ep en nv cap] with r hr price
  intro bits v hv close h
  obtain ⟨c,c₀,z,model⟩ := hr bits v hv close h
  refine ⟨c,c₀,z,?_⟩
  intro lt y hy zero near
  exact price (model lt y hy zero near)

#print axioms windowModelAnchors
end Q484.JointCrystal

