import Q484.SignedFull.ActualOrbitCosts
import Q484.SignedFull.LocalizedOrbit
namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open Q484.Quant Q484.Spectral Q484.CompareFull
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8192
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra F K] [IsScalarTower ℚ F K] (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K)


theorem OrbitLetters.dimension_le {Ξ X : Type} [Fintype X] [DecidableEq X]
    {Z : Ξ → Matrix X X K} {n r : ℕ} {x : ℝ} {digits : Fin (n*r) × Bool → ℤ → List Ξ}
    (w : OrbitLetters τ γ x Z digits) :
    Fintype.card X ≤ Fintype.card w.H * Fintype.card w.A * Fintype.card w.I := by
  have h : Fintype.card X ≤ Fintype.card ((w.H × w.A) × w.I) := calc
    _ = (1 : Matrix X X ℂ).rank := Matrix.rank_one.symm
    _ = (w.p * w.i).rank := by rw [w.hip]
    _ ≤ w.p.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _
  simpa only [Fintype.card_prod] using h

def orbitPrice {Ξ : Type} (R cap : ℝ)
    (fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop)
    (H b N steps ca ci ch : ℕ) (U V size err mat : ℝ) (cost rank : Ξ → ℕ) : Prop :=
  fit H b N steps ca ci ch U V size err ∧ mat = cap ∧
  (∀ a, rank a ≤ ⌊((ch*ca*ci : ℕ):ℝ) / R^3⌋₊) ∧
  (∀ a, cost a ≤ ⌊((ch*ca*ci : ℕ):ℝ) / R^3⌋₊)

theorem orbitGoal_of_costs {Ξ X : Type} [Fintype X] [DecidableEq X]
    {Z : Ξ → Matrix X X K} {n r : ℕ} {x : ℝ} {digits : Fin (n*r) × Bool → ℤ → List Ξ}
    (R cap : ℝ) (hR : 0 < R)
    (fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop) (H b N steps : ℕ)
    (h : ∃ w : OrbitLetters τ γ x Z digits, fit H b N steps
          (Fintype.card w.A) (Fintype.card w.I) (Fintype.card w.H) w.U w.V w.digitSize w.digitError ∧
          w.matrixSize = cap ∧
          (∀ a, (w.error a).rank ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) ∧
          (∀ a, w.cost a ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊)) :
    orbitGoal τ γ x digits (orbitPrice R cap fit) X Z H b N steps := by
  obtain ⟨w,hw,hm,hr,hc⟩ := h
  have bound := Nat.floor_mono (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (OrbitLetters.dimension_le τ γ w)) (pow_pos hR 3).le)
  exact ⟨w,hw,hm,fun a => (hr a).trans bound,fun a => (hc a).trans bound⟩

#print axioms orbitGoal_of_costs
end Q484.MovingCompare

