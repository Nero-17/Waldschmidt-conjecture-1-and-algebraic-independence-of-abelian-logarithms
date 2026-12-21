import Q484.Upper.PhysicalWindow
import Q484.Scales.PhysicalLimit

namespace Q484.SingleCrystal
open Filter Q484.Scales Q484.Upper

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure CurveNumbers (U m D : ℕ) (a W W₁ : ℝ) : Prop where
  window : PhysicalWindow U m D a W W₁
  square : (U : ℝ)^2 ≤ W
  length : m^20 ≤ 2^(U^2)

namespace CurveNumbers

variable {U m D : ℕ} {a W W₁ : ℝ} (b : CurveNumbers U m D a W W₁)
include b

theorem nodes : NodeNumbers U (U^100) m D a W := b.window.1

theorem degree {n : ℕ} (hn : n ≤ 2^(U^2)) : (n : ℝ) ≤ (2 : ℝ)^W := by
  have hc : (n : ℝ) ≤ (2 : ℝ)^(U^2) := by exact_mod_cast hn
  rw [← Real.rpow_natCast, Nat.cast_pow] at hc
  exact hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) b.square)

theorem smallCard {n : ℕ} (hn : (n : ℝ) ≤ (2 : ℝ)^((U:ℝ)/2)) :
    n ≤ 2^(U^2) := by
  have hu : 8 ≤ (U:ℝ) := b.nodes.hu
  have he : (n:ℝ) ≤ (2:ℝ)^((U:ℝ)^2) :=
    hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  rw [← Nat.cast_pow, Real.rpow_natCast] at he
  exact_mod_cast he

theorem assemble {s n : ℕ} (hs : s ≤ U) (hn : n ≤ 2^(U^2)) :
    let K := physicalK (precision a m D) W₁
    let L := physicalLength U s (physicalBase U s K (physicalW W)) K
    NodeNumbers U (U^100) m D a W ∧ (s:ℝ) ≤ U ∧ L ≤ 2^(U^2) ∧
      n ≤ 2^(U^2) ∧ ((U^2:ℕ):ℝ) ≤ (U:ℝ)^2 ∧ (n:ℝ) ≤ (2:ℝ)^W := by
  have hw := b.window.2.2.2 s hs
  exact ⟨b.nodes, Nat.cast_le.mpr hs, hw.1, hn, hw.2.1, b.degree hn⟩

end CurveNumbers

theorem curveNumbers {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop, CurveNumbers (auxU k (m i)) (m i) (D i) a
      ((m i:ℝ)*smoothR (m i)^C) ((m i:ℝ)*smoothR (m i)^(C+1)) := by
  filter_upwards [physicalWindow h hk ha hC, h.physical_limit hk,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hw hl hr
  let U := auxU k (m i)
  have hu : 1024 ≤ U := hl.1
  have hp : 0 < U := by omega
  have hm : U^2 ≤ m i := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 500)).trans hl.2.1
  have he : U ≤ U^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
  have hr' : 1 ≤ smoothR (m i) := hr
  exact ⟨hw, (show (U:ℝ)^2 ≤ (m i:ℝ) by exact_mod_cast hm).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hr' hC)),
    hl.2.2.trans (Nat.pow_le_pow_right (by decide) he)⟩

end Q484.SingleCrystal
