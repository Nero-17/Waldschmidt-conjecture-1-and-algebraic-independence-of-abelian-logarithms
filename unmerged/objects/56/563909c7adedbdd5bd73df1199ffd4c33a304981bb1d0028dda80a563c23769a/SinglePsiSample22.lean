import Q484.SignedFull.SinglePsiCosts22
import Q484.SignedFull.DirectPsiRowSample
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 8000000

open Q484.Smooth
theorem singlePsiSample22 {I J A T F S Y Base : Type} [Field F] [NumberField F] [Fintype A]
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
    ∀ {N : ℕ} [NeZero N] (lift : (Fin d → ZMod N) → Y)
      (extra price G : ℝ),
      1 ≤ d → ⌈R^31⌉₊^2 ≤ N → 2 ≤ R → 1 ≤ G → ballThreshold F / Real.log 2 ≤ G →
      0 ≤ cost → 0 ≤ extra → (((order+1)^D : ℕ):ℝ) ≤ (2:ℝ)^extra →
      cost + Real.log (((order+1)^D : ℕ):ℝ) ≤ G * Real.log 2 →
      G * R^66 * Real.log 2 + cost + extra * Real.log 2 ≤ price →
      G * R^66 ≤ price → recv ≤ price → arch + extra ≤ price →
      jetRowCosts p place order (fun u x k m =>
        (rank61SingleSymbolic f e row col W (point (lift x))
          (chosenPsiCut (terms u) (q u) (index u) c cut) k).coeff m) R 0 price price price := by
  intro entry h N _ lift extra price G hd hN hr hg hf hc he hlabels hh hcost hB hrecv ha
  have hC : 1 ≤ (((order+1)^D : ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ (order+1)^D from Nat.succ_le_of_lt (by positivity))
  obtain ⟨sample,B,_,hs,ht,hR,_,hball,_,hb⟩ :=
    Q484.Signed.Direct.psiRowSample (F:=F) (d:=d) (N:=N) R G _ hd hN hr hg hf
      (add_nonneg hc (Real.log_nonneg hC)) hh
  refine singlePsiCosts22 f e row col W point terms q index c cut order p place R cost recv arch
    h lift sample ⌈R^31⌉₊ B extra price hs ht hR hc he hlabels hball ?_ (hb.trans hB) hrecv ha
  have hmul := mul_le_mul_of_nonneg_right hb (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

#print axioms singlePsiSample22
end Q484.HeightGrid
