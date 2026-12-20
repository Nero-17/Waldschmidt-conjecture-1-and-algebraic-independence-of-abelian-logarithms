import Q484.SignedFull.DirectProductJetClear
import Q484.SignedFull.DirectChartClears
import Q484.SignedFull.DirectTorusLogCost
namespace Q484.Signed.Direct
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.HeightGrid MvPolynomial NumberField
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
open scoped Classical
variable {F G V : Type} [Field F] [NumberField F] [DecidableEq G] [Fintype G] {d J a b c e : ℕ}
local notation "X₀" => (JetIndex d J × G)
set_option maxHeartbeats 2000000

theorem actual_letter_clear {I₀ J₀ : Type}
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (poly : G → (Fin d → ℕ) → MvPolynomial V F)
    (π : Equiv.Perm X₀) (T lift : Matrix X₀ X₀ F)
    (hp : ∀ y j, (∑ t, j t) ≤ J → clearsGrid a (poly y j))
    (ht : ∀ i j, ∃ k : 𝓞 F, (b : F) * T i j = algebraMap (𝓞 F) F k)
    (hl : ∀ i j, ∃ k : 𝓞 F, (e : F) * lift i j = algebraMap (𝓞 F) F k)
    (i j : X₀) :
    clearsGrid (a*b*e) (((waveShear π (productJet J poly) *
      (waveShear π T).map (C : F →+* MvPolynomial V F) + lift.map C).map
      (chartSubstitution row col scale idx)) i j) := by
  apply Q484.HeightGrid.Direct.chartSubstitution_clearsGrid
  exact (sheared_clear π (productJet J poly) T lift (productJet_nat_clear poly hp) ht hl i j).dvd
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem actual_letter_log {N cut J p da db dw de dout din : ℕ} [Fact p.Prime]
    (hN : 0 < N) (ha : 0 < da) (hb : 0 < db)
    {ρ P b₀ M : ℝ} (hr : 8 ≤ ρ) (hP : 0 ≤ P)
    (hc : (cut:ℝ) ≤ P*ρ^b₀) (hj : (J:ℝ) ≤ P*ρ^b₀)
    (hl : Real.logb 2 N ≤ ρ) (hlc : Real.logb 2 cut ≤ ρ) (hlj : Real.logb 2 J ≤ ρ)
    (hM : 0 ≤ M) (hM' : M ≤ P*ρ^b₀) (hp : Real.logb 2 p ≤ P*ρ^b₀)
    (hrest : Real.logb 2 (da:ℝ) + Real.logb 2 (db:ℝ) + Real.logb 2 (dw:ℝ) +
      Real.logb 2 (de:ℝ) + Real.logb 2 (dout:ℝ) + Real.logb 2 (din:ℝ) ≤ P*ρ^b₀) :
    Real.logb 2 ((da * (N ^ cut * cut.factorial * J.factorial * J.factorial) * db *
      p^(2*⌈M / (Real.log p / Real.log 2)⌉₊) : ℕ):ℝ) + Real.logb 2 (dw:ℝ) +
      Real.logb 2 (de:ℝ) + Real.logb 2 (dout:ℝ) + Real.logb 2 (din:ℝ) ≤ P*ρ^(b₀+3) := by
  have htor := torus_log_scale hr hP hN hc hj hl hlc hlj
  have hlift := chosen_lift_cost p M hM
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have hj' := Nat.factorial_pos J
  have hc' := Nat.factorial_pos cut
  have hρ : 0 < ρ := by linarith
  have hs : 5+ρ^2 ≤ ρ^3 := by nlinarith only [hr, mul_le_mul_of_nonneg_right hr (sq_nonneg ρ)]
  have hscale := mul_le_mul_of_nonneg_left hs (show 0 ≤ P*ρ^b₀ by positivity)
  rw [Real.rpow_add hρ,show ρ^(2:ℝ) = ρ^2 by norm_cast] at htor
  rw [Real.rpow_add hρ,show ρ^(3:ℝ) = ρ^3 by norm_cast]
  rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity),
    Nat.cast_mul, Real.logb_mul (by positivity) (by positivity),
    Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]
  linarith only [htor,hlift,hM',hp,hrest,hscale]

#print axioms actual_letter_clear
#print axioms actual_letter_log
end Q484.Signed.Direct
