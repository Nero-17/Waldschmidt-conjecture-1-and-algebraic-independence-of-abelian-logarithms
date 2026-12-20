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

