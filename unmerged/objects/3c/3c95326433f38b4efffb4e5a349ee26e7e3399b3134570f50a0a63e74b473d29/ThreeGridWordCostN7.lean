import Q484.MixedSlots.ThreeGridIntegralCostN6
import Q484.HeightFull.ChosenJetIdealRows
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division
open scoped NumberField
set_option maxHeartbeats 2400000
theorem threeGridWordCostN7 {F A ι S T : Type} [Field F] [NumberField F]
    (z : A → ι × Fin 3 → F) (N D n : ℕ) (hn : 0 < n) (hN : 0 < N)
    (integral : ∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2)))
    (M : ℝ) (hm : 1 ≤ M) (arch : ∀ (j : F →+* ℂ) y a, ‖j (z y a)‖ ≤ M)
    (support : S → Finset T) (c : S → T → F) (word : S → T → List (ι × Fin 3))
    (hc : ∀ u t, t ∈ support u → IsIntegral ℤ ((n:F)*c u t))
    (hl : ∀ u t, t ∈ support u → (word u t).length ≤ D)
    (B : ℝ) (hb : 1 ≤ B)
    (mass : ∀ (j : F →+* ℂ) u, ∑ t ∈ support u, ‖j (c u t)‖ ≤ B) :
    let values := fun u y => ∑ t ∈ support u, c u t * ((word u t).map (z y)).prod
    let den := Ideal.span {((n*(12*N^4)^D : ℕ):𝓞 F)}
    let r := fun _ : InfinitePlace F => Real.log (B*M^D)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace F) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + D * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + D * Real.log M := by
  classical
  intro values den r
  let q := 12*N^4
  have hq : 0 < q := by unfold q; positivity
  have hm0 : 0 < M := zero_lt_one.trans_le hm
  have hb0 : 0 < B := zero_lt_one.trans_le hb
  have hp : 1 ≤ B*M^D := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hm)
  have ints (y : A) (l : List (ι × Fin 3)) :
      IsIntegral ℤ ((q:F)^l.length * (l.map (z y)).prod) := by
    induction l with
    | nil => simp [isIntegral_one]
    | cons a l ih =>
      have ha : IsIntegral ℤ ((q:F)*z y a) := by
        rcases a with ⟨i,j⟩
        fin_cases j
        · exact (integral y i).1
        · exact (integral y i).2.1
        · exact (integral y i).2.2
      rw [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
      convert ha.mul ih using 1
      ring
  refine ⟨natCast_span_ne_bot (by positivity),?_,fun _ => Real.log_nonneg hp,?_,?_⟩
  · intro u y
    refine IdealClears.sum fun t ht => idealClears_natCast ?_
    let l := word u t
    have h := (hc u t ht).mul (((isIntegral_natCast (R:=ℤ) (B:=F) q).pow (D-l.length)).mul (ints y l))
    change IsIntegral ℤ (((n*q^D:ℕ):F) * (c u t * (l.map (z y)).prod))
    rw [Nat.cast_mul,Nat.cast_pow]
    convert h using 1
    rw [← mul_assoc ((q:F)^(D-l.length)),← pow_add,Nat.sub_add_cancel (hl u t ht)]
    ring
  · intro v u y
    have bound (l : List (ι × Fin 3)) : ‖v.embedding ((l.map (z y)).prod)‖ ≤ M^l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.prod_cons,map_mul,norm_mul,List.length_cons,pow_succ']
        exact mul_le_mul (arch v.embedding y a) ih (norm_nonneg _) hm0.le
    unfold r values
    rw [Real.exp_log (zero_lt_one.trans_le hp),map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun t => ‖v.embedding (c u t)‖ * M^D) ?_).trans ?_)
    · exact fun t ht => show ‖v.embedding (c u t * ((word u t).map (z y)).prod)‖ ≤
        ‖v.embedding (c u t)‖ * M^D from by
          rw [map_mul,norm_mul]
          exact mul_le_mul_of_nonneg_left ((bound _).trans (pow_le_pow_right₀ hm (hl u t ht))) (norm_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mass v.embedding u) (by positivity)
  · unfold den r
    rw [normalizedLogNorm_natCast,Nat.cast_mul,Nat.cast_pow]
    simp only [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul hb0.ne' (by positivity),Real.log_pow]
    ring
#print axioms threeGridWordCostN7
end Q484.ChartPhysical


