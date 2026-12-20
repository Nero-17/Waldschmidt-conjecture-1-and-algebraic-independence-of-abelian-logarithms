import Q484.SignedFull.SinglePsiCosts22
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 8000000

open Q484.Smooth
theorem singlePsiExtra23 {I J A T F S Y Base : Type} [Field F] [NumberField F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype S] [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Field Base] [NumberField Base] [Algebra Base F]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : Y → A → F) (terms : S → ℕ → Finset T) (q : S → ℕ → T → MvPolynomial A F)
    (index : S → ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut order : ℕ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [Nonempty ↥(primesOverFinset place (𝓞 F))] (R cost recv arch : ℝ) :
    let entry := fun u y l m => (jetCut
      ((chosenPsiSeries f row col W (point y) (terms u) (q u) (index u) l).layer c) cut).coeff m
    jetRowCosts p place order entry R 0 cost recv arch →
    ∀ {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] (lift : X → Y)
      (sample : Finset X) (t B : ℕ) (price : ℝ),
      sample.Nonempty → t^2 ≤ sample.card → R^31 ≤ (t:ℝ) →
      0 ≤ cost → 
      ballThreshold F + sample.card * (cost + Real.log (((order+1)^D : ℕ):ℝ)) ≤ B * Real.log 2 →
      (B:ℝ) * Real.log 2 + cost + Real.log (((order+1)^D : ℕ):ℝ) ≤ price →
      (B:ℝ) ≤ price → recv ≤ price → arch + Real.log (((order+1)^D : ℕ):ℝ) / Real.log 2 ≤ price →
      jetRowCosts p place order (fun u x k m =>
        (rank61SingleSymbolic f e row col W (point (lift x))
          (chosenPsiCut (terms u) (q u) (index u) c cut) k).coeff m) R 0 price price price := by
  intro entry h X _ _ _ lift sample t B price hs ht hR hc hball hcost hB hr ha
  have hp : (1:ℝ) ≤ (((order+1)^D : ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ (order+1)^D from Nat.succ_le_of_lt (by positivity))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine singlePsiCosts22 f e row col W point terms q index c cut order p place R cost recv arch h
    lift sample t B (Real.log (((order+1)^D : ℕ):ℝ) / Real.log 2) price hs ht hR hc
    (div_nonneg (Real.log_nonneg hp) hl.le) ?_ hball ?_ hB hr ha
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm (Real.log 2),div_mul_cancel₀ _ hl.ne',
      Real.exp_log (lt_of_lt_of_le zero_lt_one hp)]
  · rwa [div_mul_cancel₀ _ hl.ne']
#print axioms singlePsiExtra23
end Q484.HeightGrid
