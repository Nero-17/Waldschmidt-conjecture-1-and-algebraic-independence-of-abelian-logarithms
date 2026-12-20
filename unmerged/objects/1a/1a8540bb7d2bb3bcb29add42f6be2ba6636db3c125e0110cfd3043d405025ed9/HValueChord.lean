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
end Q484.HeightGrid
