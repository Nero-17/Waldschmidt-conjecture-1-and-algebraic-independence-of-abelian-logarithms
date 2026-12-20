import Q484.CompareFull.PrincipalScale
import Q484.Scales.CoordinateWave
namespace Q484.SingleCrystal
open Q484.Scales Q484.Smooth Q484.CompareFull Q484.MovingCompare Filter
set_option maxHeartbeats 1400000

theorem streamPrincipalChoice {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
    let U := auxU k (seq i)
    let N := (seq i)^k
    let s := gridS k (seq i)
    let x := gridY (seq i)
    ∀ {H m : ℕ} {X Rows Cols : Type} [Fintype X] [Fintype Cols] [DecidableEq Cols]
      [Fintype Rows] [DecidableEq Rows],
    (X ≃ Fin H × Rows) → ((Fin m → Fin N) ↪ Cols) →
    ∀ {A : Matrix Rows Cols ℂ} {D : Matrix Cols Rows ℂ}, D*A = 1 →
    0 < H → 0 < m → Fintype.card X ≤ 2^(U/2) →
    ∀ (E₀ A₀ j t : ℕ), j ≤ 2^(2*U^2) → gridBits U E₀ A₀ ≤ t →
    let rank := coordinateRank H m N s x ((Fintype.card X:ℝ) / smoothR (seq i)^10)
    3 ≤ t ∧ 2*U+2*gridM U E₀+gridT U A₀+1 ≤ t ∧
    ((waveIndices x).card:ℝ) ≤ 2^t ∧ (rank:ℝ) ≤ 2^t ∧
    (Fintype.card X:ℝ) ≤ 2^t ∧ (j:ℝ) ≤ 2^t := by
  filter_upwards [principalScale paper hk,
    paper.m_top.eventually (eventually_grid_wave_card (by omega : 0 < k))] with i h hw
  intro U N s x H m X Rows Cols _ _ _ _ _ e f A D hda hH hm hd E₀ A₀ j t hj ht rank
  obtain ⟨_,_,_,hr,hbits,hu,hM,_⟩ :=
    h e f hda hH hm hd E₀ A₀ (B:=0) (by positivity)
  change 1024 ≤ U at hu
  change U^400 ≤ 2*U+2*gridM U E₀+1 at hM
  change gridP U E₀+U+(2*U+2*gridM U E₀+gridT U A₀+1)+4 ≤ gridBits U E₀ A₀ at hbits
  have hJ : 2*U^2 ≤ t := by
    calc
      _ ≤ U*U^2 := Nat.mul_le_mul_right _ (by omega)
      _ = U^3 := by ring
      _ ≤ U^400 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ t := by omega
  have lift (a b : ℕ) (ha : a ≤ 2^b) (hb : b ≤ t) : (a:ℝ) ≤ 2^t := by
    exact_mod_cast ha.trans (pow_le_pow_right₀ (by decide) hb)
  exact ⟨by omega,by omega,lift _ (U/4) hw (by omega),lift _ U hr (by omega),
    lift _ (U/2) hd (by omega),lift _ _ hj hJ⟩
#print axioms streamPrincipalChoice
end Q484.SingleCrystal
