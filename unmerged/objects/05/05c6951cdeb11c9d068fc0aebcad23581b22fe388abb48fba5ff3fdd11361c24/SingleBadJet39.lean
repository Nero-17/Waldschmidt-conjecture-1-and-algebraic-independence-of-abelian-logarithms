import Q484.SignedFull.SinglePaidTowerFixed33

namespace Q484.CompareFull.Split
open Q484.Quant Q484.Scales Q484.Smooth Q484.Main Q484.QuantTheta Q484.NodeVary
open Q484.TraceNext Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Readout Q484.Signed Q484.Height
open scoped Classical

theorem singleBadJet39 {d m r : ℕ} [NeZero (m^(2*r))]
    (hR : 16 ≤ smoothR m)
    (bad : Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (hb : bad.card * ⌊smoothR m⌋₊^40 ≤
      Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r))))) :
    let mask := (Finset.univ : Finset (JetIndex d (jetOrder m))) ×ˢ bad
    (mask.card : ℝ) * (smoothR m)^31 ≤
      Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^(2*r)))) := by
  intro mask
  have low : (16 : ℕ) ≤ ⌊smoothR m⌋₊ := Nat.le_floor (by norm_num; exact hR)
  have lo : (16 : ℝ) ≤ (⌊smoothR m⌋₊ : ℝ) := by exact_mod_cast low
  have top : smoothR m ≤ 2 * (⌊smoothR m⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (smoothR m)]
  have gain : (2 : ℝ)^31 ≤ (⌊smoothR m⌋₊ : ℝ)^9 :=
    le_trans (by norm_num : (2 : ℝ)^31 ≤ 16^9) (pow_le_pow_left₀ (by norm_num) lo 9)
  have bound : smoothR m ^ 31 ≤ (⌊smoothR m⌋₊ : ℝ)^40 := by
    calc
      _ ≤ (2 * (⌊smoothR m⌋₊ : ℝ))^31 := pow_le_pow_left₀ (by linarith) top _
      _ = (2 : ℝ)^31 * (⌊smoothR m⌋₊ : ℝ)^31 := mul_pow _ _ _
      _ ≤ (⌊smoothR m⌋₊ : ℝ)^9 * (⌊smoothR m⌋₊ : ℝ)^31 :=
        mul_le_mul_of_nonneg_right gain (by positivity)
      _ = _ := (pow_add _ 9 31).symm
  dsimp only [mask]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)) (by exact_mod_cast hb)

#print axioms singleBadJet39
end Q484.CompareFull.Split

