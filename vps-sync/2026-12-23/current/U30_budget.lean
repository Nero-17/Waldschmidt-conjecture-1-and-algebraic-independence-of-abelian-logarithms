import Q484.Perimeter.ScalarFactorNetwork

import Q484.Perimeter.Scalar
import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
open Real
open Q484.Spectral (cartesianLength)
open scoped Classical

private theorem u30_reader_log_card {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    log (Fintype.card (ReaderLabel m q)) ≤
      (m : ℝ) * log (7 * q) + log (7 * m * (q : ℝ)^2) := by
  have hm' : 0 < m := by omega
  have hq' : 0 < q := by omega
  have hc : (Fintype.card (ReaderLabel m q) : ℝ) ≤
      (7 * (q : ℝ)) ^ m * (7 * m * (q : ℝ)^2) := by
    have hn : Fintype.card (ReaderLabel m q) ≤ (7 * q)^m * (7 * m * q^2) :=
      (readerLabel_card_le hm' hq').trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right q (by decide : 5 ≤ 7)) m))
    exact_mod_cast hn
  have hp : 0 < (Fintype.card (ReaderLabel m q) : ℝ) :=
    by exact_mod_cast (show 0 < Fintype.card (ReaderLabel m q) from Fintype.card_pos)
  have hl := log_le_log hp hc
  rwa [log_mul (by positivity : (7 * (q : ℝ))^m ≠ 0)
    (by positivity : 7 * m * (q : ℝ)^2 ≠ 0), log_pow] at hl


theorem u30_budget {S : Type} [Fintype S] [DecidableEq S]
    (G : OrdinarySystem 𝕜 S) {V : Set S} {a b x : S}
    (ha : a ∈ V) (hb : b ∈ V) (hx : x ∉ V) (hab : a ≠ b)
    (m q : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    readerValue G (insert x V) (Fin m → Fin q) *
      readerValue G {a,b} (Fin m → Fin q) ≤
    readerValue G V (Fin m → Fin q) * readerValue G {a,b,x} (ReaderLabel m q) ∧
    log (Fintype.card (ReaderLabel m q)) / log 2 ≤
      (m : ℝ) * (log (7 * q) / log 2) + log (7 * m * (q : ℝ)^2) / log 2 := by
  refine ⟨reader_network_le G ha hb hx hab m q,?_⟩
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (u30_reader_log_card hm hq) (log_nonneg (by norm_num))
end Q484.Perimeter.Scalar
