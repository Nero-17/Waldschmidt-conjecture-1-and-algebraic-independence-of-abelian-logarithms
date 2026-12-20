import Q484.SignedFull.ActualSampleRaw
import Q484.SignedFull.SplitLocalized
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Scales Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192

theorem actualSampleRawCard {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {E : ℝ} (hE : 1 ≤ E) :
    ∀ᶠ i in atTop,
    let m := seq i
    ∀ {D K Cside C : ℝ} {target : Option ℝ} {power : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
    {H b N s : ℕ},
    LocalizedLetters D E target power K Cside C S g direction τ I letters H b N s →
    1 ≤ D →
    let B := (2:ℝ)^((m:ℝ)*D^(2*exponent d k)*smoothR m^E)
    (Fintype.card I:ℝ) ≤ B ∧ (H:ℝ) ≤ B := by
  filter_upwards [paperState scale hk hd hE, outer_dimensions scale hk hd] with i state dim
  intro m D K Cside C target power S g direction Ξ F _ τ I _ _ letters H b N s hlocal hD B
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

end Q484.CompareFull.Split
