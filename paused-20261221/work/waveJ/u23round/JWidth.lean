import Q484.ExtensionsFull.Dimensions

namespace Q484.ExtensionsFull
open Q484.Spectral Real

theorem packedCorrectionCapacity (A I H s U r : ℕ) (hr : 0 < r) :
    (⌊(A:ℝ)*I*H*((U:ℝ)^500)⁻¹⌋₊ : ℝ) ≤
      ((r:ℝ)*I) * ((packingBound A r s:ℝ)*H) * ((U:ℝ)^500)⁻¹ := by
  have hA : A ≤ r * packingBound A r s :=
    (Nat.le_add_right _ _).trans (packing_capacity A r s hr).1
  have hcast : (A:ℝ) ≤ (r:ℝ) * packingBound A r s := by exact_mod_cast hA
  refine (Nat.floor_le (by positivity : 0 ≤ (A:ℝ)*I*H*((U:ℝ)^500)⁻¹)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (A:ℝ)*I*H ≤ ((r:ℝ)*packingBound A r s)*I*H := by gcongr
    _ = ((r:ℝ)*I) * ((packingBound A r s:ℝ)*H) := by ring

theorem PackedWidths.effectiveLogs {A I H s D U : ℕ}
    (sizes : PackedWidths A I H s D U) (ha : 0 < A) (hi : 0 < I) (hh : 0 < H) :
    ∃ r : ℕ, 0 < r ∧
      log ((r:ℝ)*I) / log 2 ≤ U ∧
      log ((r:ℝ)*I) / log 2 + log ((packingBound A r s:ℝ)*H) / log 2 ≤
        (s:ℝ) + log D / log 2 + ((U:ℝ)^100)⁻¹ ∧
      1 ≤ (s:ℝ) - 2 * (log ((packingBound A r s:ℝ)*H) / log 2) ∧
      (⌊(A:ℝ)*I*H*((U:ℝ)^500)⁻¹⌋₊ : ℝ) ≤
        ((r:ℝ)*I) * ((packingBound A r s:ℝ)*H) * ((U:ℝ)^500)⁻¹ := by
  obtain ⟨r,c,h,hr,_,_,_,hu,hvol,hgap,hc,hb,_⟩ := sizes
  have hpos : 0 < packingBound A r s := by
    by_contra! hz
    have hcap := (packing_capacity A r s hr).1
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hcap
    omega
  have htwo : 0 < log 2 := Real.log_pos (by norm_num)
  have hcl : log ((r:ℝ)*I) / log 2 ≤ c :=
    (div_le_iff₀ htwo).2 ((Real.log_le_iff_le_exp (by positivity)).2 hc)
  have hhl : log ((packingBound A r s:ℝ)*H) / log 2 ≤ h :=
    (div_le_iff₀ htwo).2 ((Real.log_le_iff_le_exp (by positivity)).2 hb)
  exact ⟨r,hr,hcl.trans hu,(add_le_add hcl hhl).trans hvol,
    hgap.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hhl (by norm_num)) _),
    packedCorrectionCapacity A I H s U r hr⟩

end Q484.ExtensionsFull
