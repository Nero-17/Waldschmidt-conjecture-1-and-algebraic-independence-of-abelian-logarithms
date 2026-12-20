import Q484.Scales.CoordinateWave
import Q484.CompareFull.Localized
import Q484.TraceNext.PaperState
import Q484.HeightGrid.Contract
import Q484.Scales.Paper

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 2500000

private theorem rawPower {A W : ℝ} {n : ℕ}
    (h : A*(n:ℝ) ≤ W) : ((2:ℝ)^A)^n ≤ (2:ℝ)^W := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem actualSampleRaw {I J Y : Type} [Fintype I] [Fintype J]
    [Fintype (Col I J)] [Fintype Y] {len r : ℕ} {ρ P E t wave : ℝ}
    (hρ : 3 ≤ ρ) (hP : 1 ≤ P*ρ^E) (hlen : (len:ℝ) ≤ ρ) (hr : (r:ℝ) ≤ ρ)
    (hwave : wave ≤ 2^(P*ρ^E))
    (hY : (Fintype.card Y:ℝ) ≤ 2^(P*ρ^E))
    (hcol : (Fintype.card (Col I J):ℝ) ≤ 2^(P*ρ^E)) :
    let W := P*ρ^(max (E+3) t)
    let R := (2:ℝ)^W
    let B := (2:ℝ)^(P*ρ^E)
    let δ := (2:ℝ)^(-2*(W*ρ^2))
    let pairs : Finset (Y × Y) := Finset.univ
    (Fintype.card Y:ℝ) ≤ R ∧ wave ≤ R ∧ B ≤ R ∧
    wave * (B * (max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))))^len) + B + δ ≤ R ∧
    (Fintype.card (Word I J r):ℝ) *
      ((Fintype.card (Col I J):ℝ)^(2*r) * B^(2*r) * B * (B*B)) ≤ R := by
  intro W R B δ pairs
  have hρ' : 1 ≤ ρ := by linarith
  have hρ₀ : 0 < ρ := by linarith
  have hA : 0 < P*ρ^E := zero_lt_one.trans_le hP
  have hP' : 0 < P := pos_of_mul_pos_left hA (Real.rpow_nonneg hρ₀.le _)
  have hB : 2 ≤ B := by simpa [B] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hP
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hW : P*ρ^E*ρ^3 ≤ W := by
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ₀]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ'
      (le_max_left _ _)) hP'.le
  have hmajor (n : ℕ) (hn : (n:ℝ) ≤ 6*ρ+4) : B^n ≤ R := by
    apply rawPower
    refine (mul_le_mul_of_nonneg_left ?_ hA.le).trans hW
    have hs : 9 ≤ ρ^2 := by nlinarith
    exact hn.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hρ₀.le])
  have hBR : B ≤ R := by simpa using hmajor 1 (by push_cast; linarith)
  refine ⟨hY.trans hBR, hwave.trans hBR, hBR, ?_, ?_⟩
  · have hpair : (pairs.card:ℝ) ≤ B^2 := by
      simp only [pairs, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, sq]
      exact mul_self_le_mul_self (Nat.cast_nonneg _) hY
    have hbase : max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))) ≤ B^4 := by
      refine max_le (one_le_pow₀ hB₁) ?_
      rw [mul_one]
      exact (mul_le_mul hY (mul_le_mul_of_nonneg_right hpair hB₀) (by positivity) hB₀).trans
        (by exact le_of_eq (by ring))
    have hδ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by unfold W; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hmain : wave * (B * (max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))))^len)
        ≤ B^(4*len+2) := by
      refine (mul_le_mul hwave (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hbase len) hB₀)
        (by positivity) hB₀).trans ?_
      rw [pow_add, pow_mul]
      exact le_of_eq (by ring)
    have hsmall : B ≤ B^(4*len+2) := le_self_pow₀ hB₁ (by omega)
    refine (add_le_add (add_le_add hmain hsmall) (hδ.trans (hB₁.trans hsmall))).trans ?_
    refine le_trans ?_ (hmajor (4*len+2+2) (by push_cast; linarith))
    rw [pow_add B (4*len+2)]
    have hthree : 3 ≤ B^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hthree (pow_nonneg hB₀ (4*len+2))]
  · simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine le_trans ?_ (hmajor (2*r+(2*r+2*r+1+2)) (by push_cast; linarith))
    rw [pow_add, pow_add B (2*r+2*r+1), pow_add B (2*r+2*r), pow_add B (2*r), pow_one, sq]
    gcongr


theorem actualSampleRawTail {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hd : Tendsto deg atTop atTop)
    {a E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E) (t : ℝ)
    (I J : Type) [Fintype I] [Fintype J] [Fintype (Col I J)] (r : ℕ) :
    ∀ᶠ i in atTop,
    let ρ := smoothR (seq i)
    let P := (seq i:ℝ)*(deg i)^(2*a)
    let W := P*ρ^(max (E+3) t)
    let R := (2:ℝ)^W
    let B := (2:ℝ)^(P*ρ^E)
    let δ := (2:ℝ)^(-2*(W*ρ^2))
    1 ≤ B ∧ ∀ {Y : Type} [Fintype Y] {len : ℕ} {wave : ℝ},
    (len:ℝ) ≤ ρ → wave ≤ B → (Fintype.card Y:ℝ) ≤ B →
    let pairs : Finset (Y × Y) := Finset.univ
    (Fintype.card Y:ℝ) ≤ R ∧ wave ≤ R ∧ B ≤ R ∧
    wave * (B * (max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))))^len) + B + δ ≤ R ∧
    (Fintype.card (Word I J r):ℝ) *
      ((Fintype.card (Col I J):ℝ)^(2*r) * B^(2*r) * B * (B*B)) ≤ R := by
  have top := smooth_top.comp hm
  filter_upwards [top.eventually (eventually_ge_atTop 3),
    top.eventually (eventually_ge_atTop (r:ℝ)), hd.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop (Fintype.card (Col I J)))] with i hρ hr hd' hm' hc
  intro ρ P W R B δ
  have hρ' : 3 ≤ ρ := hρ
  have hm₁ : (1:ℝ) ≤ seq i := by exact_mod_cast hm'
  have hp : (seq i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd' (by positivity))
  have hmain : (seq i:ℝ) ≤ P*ρ^E := hp.trans (le_mul_of_one_le_right
    ((Nat.cast_nonneg _).trans hp) (Real.one_le_rpow (by linarith) hE))
  have hpos := hm₁.trans hmain
  have hcol : (Fintype.card (Col I J):ℝ) ≤ B := by
    refine (Nat.cast_le.mpr (show Fintype.card (Col I J) ≤ seq i from hc)).trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hmain)
    rw [Real.rpow_natCast]
    exact_mod_cast (show seq i < 2^(seq i) from Nat.lt_two_pow_self).le
  refine ⟨Real.one_le_rpow (by norm_num) (zero_le_one.trans hpos),?_⟩
  intro Y _ len wave hlen hwave hY
  exact actualSampleRaw (I := I) (J := J) (Y := Y) (t := t) (r := r)
    hρ' hpos hlen hr hwave hY hcol

end Q484.Signed

namespace Q484.CompareFull
open Q484.TraceNext Q484.Scales Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192

theorem actualSampleRawCard {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {E : ℝ} (hE : 1 ≤ E) :
    ∀ᶠ i in atTop,
    let m := seq i
    ∀ {D K C : ℝ} {target : Option ℝ} {power : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
    {H b N s : ℕ},
    LocalizedLetters D E target power K C S g direction τ I letters H b N s →
    1 ≤ D →
    let B := (2:ℝ)^((m:ℝ)*D^(2*exponent d k)*smoothR m^E)
    (Fintype.card I:ℝ) ≤ B ∧ (H:ℝ) ≤ B := by
  filter_upwards [paperState scale hk hd hE, outer_dimensions scale hk hd] with i state dim
  intro m D K C target power S g direction Ξ F _ τ I _ _ letters H b N s hlocal hD B
  refine hlocal (fun I _ _ _ H _ _ _ => (Fintype.card I:ℝ) ≤ B ∧ (H:ℝ) ≤ B) ?_
  intro _ _ _ _ _ _ _ _ _ _ G _ _ _ hN hβ signs _ _ _ _ _ _ _ _ κ letters' Z hi
    shift reg M₀ D' hDM h hem hdir hM hD' e B' hB' qG hqG
  intros
  have hcard := state S qG hi hqG
  have hdim := (dim S qG hi hqG).2.2.2.2.2
  have hmain := hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg m)
        (Real.one_le_rpow hD (show 0 ≤ 2*exponent d k by unfold exponent; positivity)))
      (Real.rpow_nonneg (smoothR_pos m).le E)))
  refine ⟨hmain, (Nat.cast_le.mpr ?_).trans hmain⟩
  rw [hdim]
  exact Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos _) _)

end Q484.CompareFull
namespace Q484.Signed
open Q484.Smooth Q484.Scales

theorem actualSampleWave {m : ℕ} {P E : ℝ} (hp : 2 ≤ P)
    (hr : 1 ≤ smoothR m) (he : 1 ≤ E) :
    ((waveIndices (gridY m)).card:ℝ) ≤ (2:ℝ)^(P*smoothR m^E) := by
  have h := coordinate_grid_wave_card m hr
  have hR : smoothR m ≤ smoothR m^E := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr he
  have hn := h.trans (mul_le_mul hp hR (zero_le_one.trans hr) (by linarith))
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hn)
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := (waveIndices (gridY m)).card)).le

end Q484.Signed
