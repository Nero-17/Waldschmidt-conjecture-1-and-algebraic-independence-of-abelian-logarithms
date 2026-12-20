import Q484.Height.BernardiComplexUnique
import Q484.HeightGrid.HValue

namespace Q484.Height
open Q484.HeightGrid PowerSeries Filter Topology

def ShortSeries (P : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ q : ℂ in 𝓝[≠] 0, Summable (fun n : ℕ => ‖coeff n P * q^n‖) ∧ hValue P q = f q

namespace ShortSeries
variable {P Q : PowerSeries ℂ} {f g : ℂ → ℂ}

theorem sub (h : ShortSeries P f) (k : ShortSeries Q g) :
    ShortSeries (P-Q) (fun q => f q - g q) := by
  filter_upwards [h,k] with q hp hq
  simp only [hValue,map_sub,sub_mul] at *
  exact ⟨(hp.1.of_norm.sub hq.1.of_norm).norm,by rw [hp.1.of_norm.tsum_sub hq.1.of_norm,hp.2,hq.2]⟩

theorem const (c : ℂ) : ShortSeries (C c) (fun _ => c) := by
  filter_upwards with q
  constructor
  · exact summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp [coeff_C,show n ≠ 0 by simpa using hn])
  · unfold hValue
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_C,hn]

theorem variableX : ShortSeries X (fun q => q) := by
  filter_upwards with q
  constructor
  · exact summable_of_ne_finset_zero (s := {1}) (by intro n hn; simp [coeff_X,show n ≠ 1 by simpa using hn])
  · unfold hValue
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [coeff_X,hn]

theorem mul (h : ShortSeries P f) (k : ShortSeries Q g) :
    ShortSeries (P*Q) (fun q => f q * g q) := by
  filter_upwards [h,k] with q hp hq
  refine ⟨?_,by rw [hValue_mul hp.1 hq.1,hp.2,hq.2]⟩
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hp.1 hq.1).congr ?_
  intro n
  apply congrArg norm
  rw [coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hn : ij.1 + ij.2 = n := by simpa using hij
  rw [← hn,pow_add]
  ring

theorem eq (h : ShortSeries P f) (k : ShortSeries Q g)
    (he : ∀ᶠ q : ℂ in 𝓝[≠] 0, f q = g q) : P = Q := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
  apply bernardi_complex_unique_of_exists
  have hh := eventually_nhdsWithin_iff.mp (((variableX.mul h).and (variableX.mul k)).and he)
  filter_upwards [hh] with q hq
  by_cases h0 : q = 0
  · subst q
    have zero (A : PowerSeries ℂ) : Q484.Signed.SeriesValue 0 (X*A) 0 := by
      have e : (fun n : ℕ => coeff n (X*A) * (0:ℂ)^n) = fun _ => 0 := by
        funext n
        cases n <;> simp [coeff_zero_eq_constantCoeff]
      unfold Q484.Signed.SeriesValue
      constructor
      · rw [e]; exact hasSum_zero
      · simp only [show ∀ n, coeff n (X*A) * (0:ℂ)^n = 0 from fun n => congrFun e n,norm_zero]
        exact summable_zero
    exact ⟨0,zero P,zero Q⟩
  obtain ⟨⟨⟨sp,ep⟩,⟨sq,eq⟩⟩,e⟩ := hq h0
  refine ⟨q * f q,⟨?_,sp⟩,⟨?_,sq⟩⟩
  · rw [← ep]
    exact sp.of_norm.hasSum
  · rw [e,← eq]
    exact sq.of_norm.hasSum
theorem X_pow (m : ℕ) : ShortSeries (X^m) (fun q => q^m) := by
  filter_upwards with q
  have h := Q484.Signed.SeriesValue.X_pow q m
  exact ⟨h.2,h.1.tsum_eq⟩

end ShortSeries
#print axioms ShortSeries.eq
end Q484.Height
