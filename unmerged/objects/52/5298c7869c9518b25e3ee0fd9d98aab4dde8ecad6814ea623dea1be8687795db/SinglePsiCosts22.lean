import Q484.HeightFull.Rank61SinglePsiEnvelope
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 8000000

open Q484.Smooth
theorem singlePsiCosts22 {I J A T F S Y Base : Type} [Field F] [NumberField F] [Fintype A]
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
      (sample : Finset X) (t B : ℕ) (extra price : ℝ),
      sample.Nonempty → t^2 ≤ sample.card → R^31 ≤ (t:ℝ) →
      0 ≤ cost → 0 ≤ extra → (((order+1)^D : ℕ):ℝ) ≤ (2:ℝ)^extra →
      ballThreshold F + sample.card * (cost + Real.log (((order+1)^D : ℕ):ℝ)) ≤ B * Real.log 2 →
      (B:ℝ) * Real.log 2 + cost + extra * Real.log 2 ≤ price →
      (B:ℝ) ≤ price → recv ≤ price → arch + extra ≤ price →
      jetRowCosts p place order (fun u x k m =>
        (rank61SingleSymbolic f e row col W (point (lift x))
          (chosenPsiCut (terms u) (q u) (index u) c cut) k).coeff m) R 0 price price price := by
  intro entry h X _ _ _ lift sample t B extra price hs ht hR hc he hlabels hball hcost hB hr ha
  obtain ⟨b,a,budget,height,hb,ha₀,hm,hrecv,harch,hbudget,hplace,hv⟩ :=
    rank61SinglePsiPlaces f e row col W point terms q index c cut order p place R cost recv arch h
  obtain ⟨bf,af,hbf,haf,hf,hi,htot⟩ :=
    rank61SinglePsiEnvelope f e row col W point terms q index c cut order p place R cost recv arch h
  have two : (1:ℝ) < 2 := by norm_num
  refine ⟨sample,t,B,fun _ => ∅,fun _ => ∅,cost + Real.log (((order+1)^D : ℕ):ℝ),
    b,fun w => a w + extra,0,budget + extra,height,arch + extra,hs,ht,hR,
    by simp,by simp,add_nonneg hc (Real.log_nonneg ?_),hball,?_,?_,?_,le_rfl,by simp,
    hb,fun v => add_nonneg (ha₀ v) he,?_,hplace,?_,?_,?_,?_⟩
  · exact_mod_cast (show 1 ≤ (order+1)^D from Nat.succ_le_of_lt (by positivity))
  · intro x
    refine ⟨bf,af,hbf,haf,?_,?_,htot⟩
    · rintro v _ ⟨u,k,hk,m,rfl⟩
      exact hf v _ ⟨u,lift x,k,hk,m,rfl⟩
    · rintro v _ ⟨u,k,hk,m,rfl⟩
      exact hi v _ ⟨u,lift x,k,hk,m,rfl⟩
  · intro v u x _ k hk m
    exact (hv u (lift x) k hk m).1 v
  · intro v u x _ k hk m
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_comm]
    exact ((hv u (lift x) k hk m).2 v).trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (rank61SingleLabelBound (e.symm ∘ collapseCol ∘ f) k order hk)).trans hlabels)
      (by positivity))
  · intro s
    have hsum := hbudget s
    simp only [coefficientCost,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
      infinite_weight_normalized,one_mul,← add_assoc] at hsum ⊢
    exact add_le_add hsum le_rfl
  · intro v
    exact add_le_add ((Real.strictMono_rpow_of_base_gt_one two).le_iff_le.mp (harch v)) le_rfl
  · simp only [pow_zero,Real.log_one,zero_div,add_zero,add_mul]
    linarith
  · simp only [pow_zero,mul_one]
    exact max_le (by simpa using (show (2:ℝ)^((B:ℝ)) ≤ (2:ℝ)^price from
      Real.rpow_le_rpow_of_exponent_le two.le hB))
      (hrecv.trans (Real.rpow_le_rpow_of_exponent_le two.le hr))
  · simpa using Real.rpow_le_rpow_of_exponent_le two.le ha

#print axioms singlePsiCosts22
end Q484.HeightGrid
