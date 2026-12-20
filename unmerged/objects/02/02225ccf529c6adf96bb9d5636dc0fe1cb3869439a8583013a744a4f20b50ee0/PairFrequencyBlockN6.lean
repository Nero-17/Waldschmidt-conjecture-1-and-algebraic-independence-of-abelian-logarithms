import Q484.MixedFull.PhysicalRegister
import Q484.JointCrystal.ManyArithmeticBlock
import Q484.SignedDirection.UnifiedStreamGuard
import Q484.SignedDirection.UnifiedGuardShiftedBudget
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
theorem pairFrequencyBlockN6 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type}
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K) (ε : ℝ)
    (hε : 0 ≤ ε) (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad)
    (good : ∀ r u, ∀ g ∉ skipped r u, ∀ α : Fin d → ℕ, jetDegree α < J₀ →
      ‖τ (a u g α) -
       τ (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K) *
       (∏ j, (U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ))) j ^ (α j) / ((α j).factorial : ℂ))‖ ≤ ε) :
    ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro r u
  obtain ⟨A,E,eqn,hr,he⟩ := physicalRegister_split J₀ τ.toRingHom (a u)
    (fun g => τ (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K))
    (U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ))) (skipped r u) hε (good r u)
  exact ⟨A,E,eqn,hr.trans (budget r u),he⟩
#print axioms pairFrequencyBlockN6
end Q484.MovingCompare

