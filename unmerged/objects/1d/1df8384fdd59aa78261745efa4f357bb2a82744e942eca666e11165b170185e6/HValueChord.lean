import Q484.HeightGrid.HValue
namespace Q484.HeightGrid
open PowerSeries
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {q : K} {r : ℝ} {P Q : PowerSeries K} {a b : K}

def Specializes (q : K) (r : ℝ) (P : PowerSeries K) (a : K) : Prop :=
  1 ≤ r ∧ r * ‖q‖ < 1 ∧ (∃ A : ℝ, ∀ n : ℕ, ‖coeff n P‖ ≤ A * r^n) ∧ hValue P q = a

namespace Specializes

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem of_bound (hr : 1 ≤ r) (hq : r * ‖q‖ < 1) {A : ℝ}
    (h : ∀ n, ‖coeff n P‖ ≤ A * r^n) : Specializes q r P (hValue P q) :=
  ⟨hr,hq,⟨A,h⟩,rfl⟩

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem const (hr : 1 ≤ r) (hq : r * ‖q‖ < 1) (x : K) : Specializes q r (C x) x := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  refine ⟨hr,hq,⟨‖x‖,?_⟩,?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp [coeff_C,hn,show 0 ≤ ‖x‖ * r^n by positivity]
  · unfold hValue
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_C,hn]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem variableX (hr : 1 ≤ r) (hq : r * ‖q‖ < 1) : Specializes q r X q := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  refine ⟨hr,hq,⟨1,?_⟩,?_⟩
  · intro n
    by_cases hn : n = 1
    · simpa [hn] using hr
    · simp [coeff_X,hn,show 0 ≤ r^n by positivity]
  · unfold hValue
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [coeff_X,hn]

omit [IsUltrametricDist K] in
theorem summable (h : Specializes q r P a) : Summable (fun n => ‖coeff n P * q^n‖) :=
  hValue_summable h.2.2.1.choose_spec (zero_le_one.trans h.1) h.2.1

theorem mul (h : Specializes q r P a) (k : Specializes q r Q b) :
    Specializes q r (P*Q) (a*b) :=
  ⟨h.1,h.2.1,⟨_,hCoeff_mul h.2.2.1.choose_spec k.2.2.1.choose_spec (zero_le_one.trans h.1)⟩,
    by rw [hValue_mul h.summable k.summable,h.2.2.2,k.2.2.2]⟩

theorem sub (h : Specializes q r P a) (k : Specializes q r Q b) :
    Specializes q r (P-Q) (a-b) := by
  obtain ⟨A,hA⟩ := h.2.2.1
  obtain ⟨B,hB⟩ := k.2.2.1
  refine ⟨h.1,h.2.1,⟨A+B,fun n => ?_⟩,?_⟩
  · rw [map_sub,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hA n) (hB n))
  · rw [← h.2.2.2,← k.2.2.2]
    unfold hValue
    simp only [map_sub,sub_mul]
    exact h.summable.of_norm.tsum_sub k.summable.of_norm

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem eq (h : Specializes q r P a) (k : Specializes q r Q b) (e : P = Q) : a = b :=
  h.2.2.2.symm.trans ((congrArg (fun Z => hValue Z q) e).trans k.2.2.2)

end Specializes
variable {T U R S A B : PowerSeries K} {xq yq s : K}

theorem hValue_chord [CharZero K] (xr yr slope : K) (hn : q ≠ 0)
    (hne : xr ≠ xq)
    (ht : Specializes q r T (hValue T q)) (hu : Specializes q r U (hValue U q))
    (hr : Specializes q r R (hValue R q)) (hs : Specializes q r S (s/q))
    (ha : Specializes q r A (q^2*xq)) (hb : Specializes q r B (q^3*yq))
    (form : C 2 * (X^2*C xr - A) * (T*U) =
      S * (B - X^3*C yr - C (2*slope)*X*(X^2*C xr - A)) * R) :
    hValue T q * hValue U q =
      -s * (slope + (yr-yq)/(2*(xr-xq))) * hValue R q := by
  have hv := Specializes.variableX ht.1 ht.2.1
  have hC := Specializes.const ht.1 ht.2.1
  have h2 : Specializes q r (X^2) (q^2) := by simpa [pow_two] using hv.mul hv
  have h3 : Specializes q r (X^3) (q^3) := by simpa only [pow_succ] using h2.mul hv
  have hd := (h2.mul (hC xr)).sub ha
  have h := (((hC 2).mul hd).mul (ht.mul hu)).eq
    ((hs.mul ((hb.sub (h3.mul (hC yr))).sub (((hC (2*slope)).mul hv).mul hd))).mul hr) form
  have hdiff := sub_ne_zero.mpr hne
  have he : (2:K)*(q^2*xr-q^2*xq) ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ hn) hdiff)
  apply mul_left_cancel₀ he
  rw [h]
  field_simp
  <;> ring

theorem hValue_opposite (xt : K) (hn : q ≠ 0)
    (ht : Specializes q r T (hValue T q)) (hu : Specializes q r U (hValue U q))
    (hs : Specializes q r S (s/q)) (ha : Specializes q r A (q^2*xq))
    (form : T*U = S*S*(A-X^2*C xt)) :
    hValue T q * hValue U q = s^2 * (xq-xt) := by
  have hv := Specializes.variableX ht.1 ht.2.1
  have h2 : Specializes q r (X^2) (q^2) := by simpa [pow_two] using hv.mul hv
  rw [(ht.mul hu).eq ((hs.mul hs).mul (ha.sub (h2.mul (Specializes.const ht.1 ht.2.1 xt)))) form]
  field_simp
  <;> ring

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem hValue_x_ne {p : ℝ} (hp : 1 < p) (hn : q ≠ 0) (hq : ‖q‖ ≤ (p^6)⁻¹)
    (ha : Specializes q r A (q^2*xq)) (unit : ‖hValue A q‖ = 1)
    {xr : K} (hx : ‖xr‖ ≤ p^2) : xr ≠ xq := by
  have hp0 := zero_lt_one.trans hp
  rw [ha.2.2.2,norm_mul,norm_pow] at unit
  have he : ‖q‖*p < 1 := by
    calc
      _ ≤ (p^6)⁻¹ * p := mul_le_mul_of_nonneg_right hq hp0.le
      _ < 1 := (inv_mul_lt_iff₀ (by positivity : 0 < p^6)).mpr (by
        rw [mul_one]; simpa using pow_lt_pow_right₀ hp (by decide : 1 < 6))
  intro h
  rw [h] at hx
  have hh := mul_le_mul_of_nonneg_left hx (sq_nonneg ‖q‖)
  rw [unit,← mul_pow] at hh
  nlinarith [mul_pos (norm_pos_iff.mpr hn) hp0]

end Q484.HeightGrid
