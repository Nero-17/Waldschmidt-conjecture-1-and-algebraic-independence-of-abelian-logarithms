import Q484.HeightDisk.LongW

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type*} [NormedField K]

private noncomputable def longStep (E : WeierstrassCurve K) (W : PowerSeries K) :
    PowerSeries K :=
  1 + C E.a₁ * X * W + C E.a₂ * X^2 * W + C E.a₃ * X^3 * W^2 +
    C E.a₄ * X^4 * W^2 + C E.a₆ * X^6 * W^3

private theorem mulAgree {n : ℕ} {A B U V : PowerSeries K}
    (ha : ∀ i < n, coeff i A = coeff i B) (hu : ∀ i < n, coeff i U = coeff i V) :
    ∀ i < n, coeff i (A * U) = coeff i (B * V) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ hjk
  have he : j + k = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
  exact congrArg₂ (· * ·) (ha j (by omega)) (hu k (by omega))

private theorem shiftAgree {n : ℕ} {A B : PowerSeries K} (a : K) (d : ℕ)
    (hd : 0 < d) (ha : ∀ i < n, coeff i A = coeff i B) :
    coeff n (C a * X^d * A) = coeff n (C a * X^d * B) := by
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split
  · rw [ha _ (by omega)]
  · rfl

private theorem longStep_eq (E : WeierstrassCurve K) {n : ℕ} {A B : PowerSeries K}
    (ha : ∀ i < n, coeff i A = coeff i B) :
    coeff n (longStep E A) = coeff n (longStep E B) := by
  have h2 : ∀ i < n, coeff i (A^2) = coeff i (B^2) := by
    simp only [pow_two]
    exact mulAgree ha ha
  have h3 : ∀ i < n, coeff i (A^3) = coeff i (B^3) := by
    rw [pow_succ A 2, pow_succ B 2]
    exact mulAgree h2 ha
  have h1 := shiftAgree E.a₁ 1 (by decide) ha
  simp only [pow_one] at h1
  simp only [longStep, map_add, h1, shiftAgree E.a₂ 2 (by decide) ha,
    shiftAgree E.a₃ 3 (by decide) h2, shiftAgree E.a₄ 4 (by decide) h2,
    shiftAgree E.a₆ 6 (by decide) h3]

private noncomputable def longCoeff (E : WeierstrassCurve K) (n : ℕ) : K :=
  coeff n (longStep E (PowerSeries.mk fun i => if _h : i < n then longCoeff E i else 0))
termination_by n

theorem longW_existsUnique (E : WeierstrassCurve K) :
    ∃! W : PowerSeries K, LongWEquation E W := by
  let W := PowerSeries.mk (longCoeff E)
  have hw : W = longStep E W := by
    ext n
    change coeff n (PowerSeries.mk (longCoeff E)) = _
    rw [coeff_mk, longCoeff]
    apply longStep_eq
    intro i hi
    simp [W, hi]
  refine ⟨W, hw, ?_⟩
  intro A hA
  change A = longStep E A at hA
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact (congrArg (fun B : PowerSeries K => coeff n B) hA).trans
      ((longStep_eq E ih).trans (congrArg (fun B : PowerSeries K => coeff n B) hw.symm))

#print axioms longW_existsUnique
end Q484.HeightDisk
