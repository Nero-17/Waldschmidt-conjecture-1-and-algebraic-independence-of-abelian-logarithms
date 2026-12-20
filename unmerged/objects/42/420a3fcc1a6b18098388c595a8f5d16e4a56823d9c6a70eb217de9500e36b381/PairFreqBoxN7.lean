import Q484.JointCrystal.PairFrequencyMatrixN6
import Q484.Arch.FourierJet
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
open Q484.SingleCrystal Q484.HeightGrid IsDedekindDomain NumberField
open scoped NumberField
set_option maxHeartbeats 7500000
open Q484.General Q484.Mixed Q484.Crystal Q484.JointCrystal Q484.CrystalFull Q484.TraceNext Q484.HeightFull
open Q484.Arch Matrix
theorem pairFreqBoxN7 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (candidate : Fin k × β → BoundedFrequency d m → G → (Fin d → ℕ) → K)
    {L H B q : ℕ} {A C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ A) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (A * (2 * L)) ^ J₀ * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J₀ + d < q)
    (ρ M δ ε : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (total : ρ + (1 / 2 : ℝ) ^ q + (J₀ : ℝ) * M ^ J₀ * ((d:ℝ)*δ*m) ≤ ε)
    (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad) :
    let z := fun (r : Fin k × β) (u : BoundedFrequency d m) (g : G) =>
      τ (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K)
    let v := fun (r : Fin k × β) (u : BoundedFrequency d m) =>
      U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ))
    (∀ r u, ∀ g ∉ skipped r u, ∃ (c : (Fin d → ℤ) → ℂ) (w : (Fin d → ℤ) → Fin d → ℂ),
      (∀ b i, ‖w b i‖ ≤ A * (shellRadius b : ℝ)) ∧
      (∀ b, 0 < shellRadius b → ‖c b‖ ≤ (2 : ℝ)^H * (C / (shellRadius b : ℝ))^q) ∧
      ∀ α : Fin d → ℕ, Q484.Smooth.jetDegree α < J₀ →
        let term := fun b => c b * ∏ i, w b i ^ α i / ((α i).factorial : ℂ)
        HasSum term (z r u g * ∏ j, v r u j ^ α j / ((α j).factorial : ℂ)) ∧
        ‖τ (candidate r u g α) - ∑ b ∈ retainedModes d L, term b‖ ≤ ρ) →
    (∀ r u j, ‖v r u j‖ ≤ M) →
    (∀ r s u, ∀ g ∉ skipped r u, g ∉ skipped s u →
      z r u g = z s u g ∧ ∀ i j, ‖U₀ r.1 i j - U₀ s.1 i j‖ ≤ δ) →
    ∃ a : BoundedFrequency d m → G → (Fin d → ℕ) → K,
      (∀ u g, (a u g = 0 ∧ ∀ r, g ∈ skipped r u) ∨
        ∃ r, g ∉ skipped r u ∧ a u g = candidate r u g) ∧
    ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro z v boxes bound overlap
  refine pairFrequencyMatrixN6 τ χ phase hq U₀ candidate (ρ + (1 / 2 : ℝ)^q) M δ ε
    hM hδ hε total skipped budget ?_ bound overlap
  intro r u g hg α hα
  obtain ⟨c,w,hw,hdec,hseries⟩ := boxes r u g hg
  obtain ⟨hs,hr⟩ := hseries α hα
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hr ?_)
  rw [norm_sub_rev]
  apply retained_error hl (zero_le_one.trans ha) hc cut cost hb hd _ hs
  intro h b hu
  have hp : 0 < shellRadius b := lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu).1
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hdec b hp) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (shellJet_coeff hu ha _ (hw b) α (Nat.le_of_lt hα)) (by positivity)
#print axioms pairFreqBoxN7
end Q484.MovingCompare
