import Q484.HeightFull.Rank61SinglePsiPlaces
import Q484.HeightFull.Rank61SingleLabelBound
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3000000

theorem rank61SinglePsiEnvelope {I J A T F S Y Base : Type} [Field F] [NumberField F] [Fintype A]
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
    jointEnvelope (K:=F) (fun z => ∃ u y k, (∑ j, k j) ≤ order ∧ ∃ m,
      (rank61SingleSymbolic f e row col W (point y)
        (chosenPsiCut (terms u) (q u) (index u) c cut) k).coeff m = z)
      (cost + Real.log (((order+1)^D : ℕ) : ℝ)) := by
  intro entry h
  obtain ⟨b,a,budget,height,hb,ha,hm,_,_,hc,_,hv⟩ :=
    rank61SinglePsiPlaces f e row col W point terms q index c cut order p place R cost recv arch h
  let C : ℝ := ((order+1)^D : ℕ)
  have hC : 1 ≤ C := by
    unfold C
    exact_mod_cast (show 1 ≤ (order+1)^D from Nat.succ_le_of_lt (by positivity))
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨fun v => b v * Real.log 2,fun v => a v * Real.log 2 + Real.log C,
    fun v => mul_nonneg (hb v) h2,
    fun v => add_nonneg (mul_nonneg (ha v) h2) (Real.log_nonneg hC),?_,?_,?_⟩
  · rintro v _ ⟨u,y,k,hk,m,rfl⟩
    dsimp only
    rw [mul_comm (b v), ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (hv u y k hk m).1 v
  · rintro v _ ⟨u,y,k,hk,m,rfl⟩
    rw [Real.exp_add,Real.exp_log (lt_of_lt_of_le zero_lt_one hC),mul_comm (a v),
      ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm _ C]
    refine ((hv u y k hk m).2 v).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Nat.cast_le.mpr (rank61SingleLabelBound (e.symm ∘ collapseCol ∘ f) k order hk)
  · intro s
    have scale : coefficientCost s (fun v => b v * Real.log 2) (fun v => a v * Real.log 2) =
        coefficientCost s b a * Real.log 2 := by
      simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
    have total := (mul_le_mul_of_nonneg_right (hc s) h2).trans hm
    rw [← scale] at total
    simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, ← add_assoc] at total ⊢
    exact add_le_add total le_rfl

#print axioms rank61SinglePsiEnvelope
end Q484.HeightGrid