import Q484.SignedFull.ActualTrimFee
import Q484.SignedFull.ActualDirectedPad
import Q484.TraceNext.RankUniform
import Q484.Scales.TensorScale

namespace Q484.Signed
open Q484.Smooth Q484.Scales Q484.Local Q484.TraceNext Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem actualTotalFeeScale (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ smoothR m ∧ 2*(1+6*(c:ℝ)) ≤ smoothR m^28 := by
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (2*(1+6*(c:ℝ))))] with m h h'
  exact ⟨h,h'.trans (by simpa only [pow_one] using
    pow_le_pow_right₀ h (by decide : 1 ≤ (28:ℕ)))⟩

theorem actualTotalFee {F Y : Type} [Field F] [Fintype Y] [DecidableEq Y]
    {c deleted m : ℕ} (hR : 1 ≤ smoothR m)
    (hc : 2*(1+6*(c:ℝ)) ≤ smoothR m^28)
    (T U : Matrix Y Y F) (π : Equiv.Perm Y)
    (ht : ((1-T).rank:ℝ)*smoothR m^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)))
    (hu : ((1-U).rank:ℝ)*smoothR m^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*smoothR m^31 ≤ Fintype.card Y)
    {H N b₀ len rank : ℕ} {δ : ℝ}
    (dim : Fintype.card Y = H*N^b₀)
    (hlen : 1 ≤ len) (hl : (len:ℝ) ≤ smoothR m)
    (hr : (rank:ℝ) ≤ δ*Fintype.card Y) :
    let R := smoothR m
    let rc := (1-waveShear π T).rank
    let rl := deleted + (1-U).rank + rc
    let base := ⌊((H*N^b₀ : ℕ):ℝ) / R^3⌋₊
    let extra := ⌊(Fintype.card Y:ℝ)*(1+6*(c:ℝ))/R^31⌋₊
    let fee := len*(base + extra)
    len*(base+rc+rl) ≤ fee ∧
    (∀ (H' A I : Type) [Fintype H'] [Fintype A] [Fintype I],
      Fintype.card H' = H → H*Fintype.card A*Fintype.card I - H*N^b₀ ≤ base →
      Fintype.card ((H' × A) × I) - Fintype.card Y ≤ fee) ∧
    rank + (waveIndices (gridY m)).card*(fee+fee) ≤
      ⌊(Fintype.card Y:ℝ)/stationWeight R δ⌋₊ := by
  intro R rc rl base extra fee
  have hpos : 0 < R := smoothR_pos _
  obtain ⟨hf,total⟩ := actualTrimFee hpos T U π ht hu hd H N b₀ len rank R (gridY m)
    (by rw [gridY_cube]; exact hR)
  refine ⟨hf,fun H' A I _ _ _ hh hp => actualDirectedFee hh dim hp hf hlen,?_⟩
  have hb : (base:ℝ)*R^3 ≤ Fintype.card Y := by
    rw [dim]
    exact (le_div_iff₀ (by positivity : 0 < R^3)).mp (Nat.floor_le (by positivity))
  have he : (extra:ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(1+6*(c:ℝ)) :=
    (le_div_iff₀ (by positivity : 0 < R^31)).mp (Nat.floor_le (by positivity))
  have he' : 2*(extra:ℝ)*R^3 ≤ (Fintype.card Y:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < R^28)
    calc
      _ = 2*((extra:ℝ)*R^31) := by ring
      _ ≤ 2*((Fintype.card Y:ℝ)*(1+6*(c:ℝ))) := by linarith only [he]
      _ = (Fintype.card Y:ℝ)*(2*(1+6*(c:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have hfee : (4*R*(fee:ℝ))*R ≤ 6*(Fintype.card Y:ℝ) := by
    unfold fee
    rw [Nat.cast_mul,Nat.cast_add]
    calc
      _ ≤ 4*R*(R*((base:ℝ)+extra))*R := by gcongr
      _ ≤ _ := by linarith only [hb,he']
  obtain ⟨hw,hwR,hwc⟩ := stationWeight_bounds (δ := δ) hpos
  have h₁ := hwc _ _ hr
  have h₂ := mul_le_mul_of_nonneg_left hwR (show 0 ≤ 4*R*(fee:ℝ) by positivity)
  rw [gridY_cube] at total
  apply Nat.le_floor
  apply (le_div_iff₀ hw).mpr
  refine (mul_le_mul_of_nonneg_right total hw.le).trans ?_
  change ((rank:ℝ)+4*R*fee)*stationWeight R δ ≤ _
  linarith only [h₁,h₂,hfee]

end Q484.Signed
