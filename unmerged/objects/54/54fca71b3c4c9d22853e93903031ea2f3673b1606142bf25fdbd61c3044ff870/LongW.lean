import Q484.HeightDisk.UnitOps

namespace Q484.HeightDisk

open PowerSeries
variable {K : Type*} [NormedField K]

def LongWEquation (E : WeierstrassCurve K) (W : PowerSeries K) : Prop :=
  W = 1 + C E.a₁ * X * W + C E.a₂ * X^2 * W + C E.a₃ * X^3 * W^2 +
    C E.a₄ * X^4 * W^2 + C E.a₆ * X^6 * W^3

variable [IsUltrametricDist K]

private theorem addBound {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

private theorem mulBound {n : ℕ} {A B : PowerSeries K}
    (ha : ∀ i < n, ‖coeff i A‖ ≤ 1) (hb : ∀ i < n, ‖coeff i B‖ ≤ 1) :
    ∀ i < n, ‖coeff i (A * B)‖ ≤ 1 := by
  intro i hi
  rw [coeff_mul]
  have aux (s : Finset (ℕ × ℕ)) (hs : ∀ ij ∈ s, ij.1 + ij.2 = i) :
      ‖∑ ij ∈ s, coeff ij.1 A * coeff ij.2 B‖ ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih =>
      rw [Finset.sum_insert h]
      apply addBound
      · have he := hs a (Finset.mem_insert_self _ _)
        rw [norm_mul]
        exact mul_le_one₀ (ha _ (by omega)) (norm_nonneg _) (hb _ (by omega))
      · exact ih fun ij hij => hs ij (Finset.mem_insert_of_mem hij)
  exact aux _ fun _ hij => Finset.HasAntidiagonal.mem_antidiagonal.mp hij

private theorem shiftBound {n : ℕ} {A : PowerSeries K} {a : K}
    (d : ℕ) (hd : 0 < d) (ha : ‖a‖ ≤ 1) (h : ∀ i < n, ‖coeff i A‖ ≤ 1) :
    ‖coeff n (C a * X^d * A)‖ ≤ 1 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split
  · rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) (h _ (by omega))
  · simp

theorem longW (E : WeierstrassCurve K) (W : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) (hw : LongWEquation E W) :
    UnitBound 1 W ∧ coeff 1 W = E.a₁ := by
  unfold LongWEquation at hw
  have hc : constantCoeff W = 1 := by
    simpa using congrArg (fun A : PowerSeries K => constantCoeff A) hw
  refine ⟨⟨hc, ?_⟩, ?_⟩
  · simp only [one_pow]
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hsq : ∀ i < n, ‖coeff i (W^2)‖ ≤ 1 := by
        rw [pow_two]
        exact mulBound ih ih
      have hcu : ∀ i < n, ‖coeff i (W^3)‖ ≤ 1 := by
        rw [pow_succ]
        exact mulBound hsq ih
      rw [hw]
      simp only [map_add]
      refine addBound (addBound (addBound (addBound (addBound ?_ ?_) ?_) ?_) ?_) ?_
      · rw [coeff_one]
        split <;> simp
      · simpa only [pow_one] using shiftBound 1 (by decide) h1 ih
      · exact shiftBound 2 (by decide) h2 ih
      · exact shiftBound 3 (by decide) h3 hsq
      · exact shiftBound 4 (by decide) h4 hsq
      · exact shiftBound 6 (by decide) h6 hcu
  · rw [hw]
    norm_num [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_zero_eq_constantCoeff, hc,
      coeff_X_mul]

#print axioms longW
end Q484.HeightDisk
