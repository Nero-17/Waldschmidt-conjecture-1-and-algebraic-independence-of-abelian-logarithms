import Q484.JointCrystal.PairFrequencyN6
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
theorem pairFrequencyEntryN6 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type}
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K) (ε : ℝ)
    (err : Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (rank : ∀ r u, (err r u).rank ≤ bad)
    (op : ∀ r u (x : JetIndex d J₀ × G → ℂ),
      ‖((productJet J₀ (a u)).map τ.toRingHom -
        frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u -
        err r u).mulVec x‖ ≤ ε * ‖x‖) (hε : 0 ≤ ε) :
    ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  refine pairFrequencyN6 τ χ phase hq U₀ a ε err rank ?_
  intro r u j i
  let x : JetIndex d J₀ × G → ℂ := Pi.single j 1
  have hx : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro t
    by_cases ht : t = j
    · simp [x,ht]
    · simp [x,Pi.single_eq_of_ne ht]
  have h := (norm_le_pi_norm _ i).trans ((op r u x).trans (mul_le_of_le_one_right hε hx))
  simp only [x, Matrix.mulVec_single_one] at h
  exact h
#print axioms pairFrequencyEntryN6
end Q484.MovingCompare
