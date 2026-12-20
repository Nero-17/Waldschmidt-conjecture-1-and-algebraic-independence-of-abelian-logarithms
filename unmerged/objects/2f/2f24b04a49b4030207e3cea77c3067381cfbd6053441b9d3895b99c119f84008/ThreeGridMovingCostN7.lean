import Q484.MixedSlots.ThreeGridWordCostN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division
open scoped NumberField
set_option maxHeartbeats 2600000
theorem threeGridMovingCostN7 {F A ι S T : Type} [Field F] [NumberField F]
    (z : A → ι × Fin 3 → F) (D : ℕ) (Q : Ideal (𝓞 F)) (X : A → Ideal (𝓞 F))
    (hQ : Q ≠ ⊥) (hX : ∀ y, X y ≠ ⊥) (hz : ∀ y i, IdealClears (X y) (z y i))
    (M : A → InfinitePlace F → ℝ) (hm : ∀ y v, 1 ≤ M y v)
    (arch : ∀ (v : InfinitePlace F) y a, ‖v.embedding (z y a)‖ ≤ M y v)
    (support : S → Finset T) (c : S → T → F) (word : S → T → List (ι × Fin 3))
    (hc : ∀ u t, t ∈ support u → IdealClears Q (c u t))
    (hl : ∀ u t, t ∈ support u → (word u t).length ≤ D)
    (B : InfinitePlace F → ℝ) (hb : ∀ v, 1 ≤ B v)
    (mass : ∀ (v : InfinitePlace F) u, ∑ t ∈ support u, ‖v.embedding (c u t)‖ ≤ B v)
    (H : ℝ) (price : ∀ y, normalizedLogNorm Q + D * normalizedLogNorm (X y) +
      coefficientCost ∅ (fun _ => 0) (fun v => Real.log (B v) + D * Real.log (M y v)) ≤ H) :
    let values := fun u y => ∑ t ∈ support u, c u t * ((word u t).map (z y)).prod
    let den := fun y => Q * X y^D
    let r := fun y v => Real.log (B v) + D * Real.log (M y v)
    (∀ y, den y ≠ ⊥) ∧ (∀ u y, IdealClears (den y) (values u y)) ∧
    (∀ y v, 0 ≤ r y v) ∧ (∀ (v : InfinitePlace F) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r y v)) ∧
    ∀ y, normalizedLogNorm (den y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H := by
  classical
  intro values den r
  have clear (y : A) (l : List (ι × Fin 3)) : IdealClears (X y ^ l.length) (l.map (z y)).prod := by
    induction l with
    | nil =>
      intro a _
      exact ⟨a,by simp⟩
    | cons a l ih =>
      rw [List.length_cons,List.map_cons,List.prod_cons,pow_succ']
      exact (hz y a).mul ih
  refine ⟨fun y => mul_ne_zero hQ (pow_ne_zero D (hX y)),?_,?_,?_,?_⟩
  · intro u y
    exact IdealClears.sum fun t ht =>
      (hc u t ht).mul ((clear y (word u t)).restrict (Ideal.pow_le_pow_right (hl u t ht)))
  · intro y v
    exact add_nonneg (Real.log_nonneg (hb v)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hm y v)))
  · intro v u y
    have bound (l : List (ι × Fin 3)) : ‖v.embedding ((l.map (z y)).prod)‖ ≤ M y v ^ l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.prod_cons,map_mul,norm_mul,List.length_cons,pow_succ']
        exact mul_le_mul (arch v y a) ih (norm_nonneg _) (zero_le_one.trans (hm y v))
    unfold r values
    rw [← Real.log_pow,Real.exp_add,Real.exp_log (zero_lt_one.trans_le (hb v)),
      Real.exp_log (pow_pos (zero_lt_one.trans_le (hm y v)) _),map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun t => ‖v.embedding (c u t)‖ * M y v^D) ?_).trans ?_)
    · intro t ht
      rw [map_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left ((bound _).trans (pow_le_pow_right₀ (hm y v) (hl u t ht))) (norm_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mass v u) (pow_nonneg (zero_le_one.trans (hm y v)) _)
  · intro y
    have q : (Ideal.absNorm Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hQ)
    have x : (Ideal.absNorm (X y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hX y))
    have he : normalizedLogNorm (den y) = normalizedLogNorm Q + D * normalizedLogNorm (X y) := by
      unfold den normalizedLogNorm
      rw [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,Real.log_mul q (pow_ne_zero D x),Real.log_pow,add_div,mul_div_assoc]
    rw [he]
    exact price y
#print axioms threeGridMovingCostN7
end Q484.ChartPhysical
