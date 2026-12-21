import Q484.HeightDisk.LongW
import Q484.HeightDisk.LongField

namespace Q484.Signed.Direct
open PowerSeries Q484.HeightDisk
variable {F : Type} [NormedField F] (S : Subring F)

private theorem long_mul_mem {n : ℕ} {A B : PowerSeries F}
    (ha : ∀ i < n, coeff i A ∈ S) (hb : ∀ i < n, coeff i B ∈ S) :
    ∀ i < n, coeff i (A * B) ∈ S := by
  intro i hi
  rw [coeff_mul]
  apply S.sum_mem
  intro j hj
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  exact S.mul_mem (ha _ (by omega)) (hb _ (by omega))

private theorem long_shift_mem {n : ℕ} {A : PowerSeries F} {a : F}
    (d : ℕ) (hd : 0 < d) (ha : a ∈ S) (h : ∀ i < n, coeff i A ∈ S) :
    coeff n (C a * X^d * A) ∈ S := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split
  · exact S.mul_mem ha (h _ (by omega))
  · simp

theorem psi_longW_mem (E : WeierstrassCurve F) (W : PowerSeries F)
    (h1 : E.a₁ ∈ S) (h2 : E.a₂ ∈ S) (h3 : E.a₃ ∈ S)
    (h4 : E.a₄ ∈ S) (h6 : E.a₆ ∈ S) (hw : LongWEquation E W) :
    (∀ n, coeff n W ∈ S) ∧ (∀ n, coeff n (longField E W) ∈ S) := by
  have one (n : ℕ) : coeff n (1 : PowerSeries F) ∈ S := by
    rw [coeff_one]
    split <;> simp
  have hW (n : ℕ) : coeff n W ∈ S := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hsq : ∀ i < n, coeff i (W^2) ∈ S := by
        rw [pow_two]
        exact long_mul_mem S ih ih
      have hcu : ∀ i < n, coeff i (W^3) ∈ S := by
        rw [pow_succ]
        exact long_mul_mem S hsq ih
      unfold LongWEquation at hw
      rw [hw]
      simp only [map_add]
      refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (one n) ?_) ?_) ?_) ?_) ?_
      · simpa only [pow_one] using long_shift_mem S 1 (by decide) h1 ih
      · exact long_shift_mem S 2 (by decide) h2 ih
      · exact long_shift_mem S 3 (by decide) h3 hsq
      · exact long_shift_mem S 4 (by decide) h4 hsq
      · exact long_shift_mem S 6 (by decide) h6 hcu
  refine ⟨hW,?_⟩
  intro n
  have shift (d : ℕ) (A : PowerSeries F) (ha : ∀ i, coeff i A ∈ S) :
      coeff n (X^d * A) ∈ S := by
    rw [coeff_X_pow_mul']
    split
    · exact ha _
    · exact S.zero_mem
  have const {a : F} (ha : a ∈ S) (i : ℕ) : coeff i (C a) ∈ S := by
    rw [coeff_C]
    split <;> simp [ha]
  have two : (2:F) ∈ S := by simpa using S.natCast_mem 2
  have three : (3:F) ∈ S := by simpa using S.natCast_mem 3
  simp only [longField,map_sub]
  refine S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem (one n) ?_)
    (shift 2 _ (const h2))) (shift 3 _ ?_)) (shift 4 _ ?_)) (shift 6 _ ?_)
  · simpa only [pow_one] using shift 1 _ (const h1)
  · intro i
    rw [coeff_C_mul]
    exact S.mul_mem (S.mul_mem two h3) (hW i)
  · intro i
    rw [coeff_C_mul]
    exact S.mul_mem (S.mul_mem two h4) (hW i)
  · intro i
    rw [coeff_C_mul]
    exact S.mul_mem (S.mul_mem three h6)
      (long_mul_mem S (fun j _ => hW j) (fun j _ => hW j) i (Nat.lt_succ_self i))

#print axioms psi_longW_mem
end Q484.Signed.Direct
