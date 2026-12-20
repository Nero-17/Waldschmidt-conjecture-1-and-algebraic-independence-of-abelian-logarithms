import Q484.JointCrystal.PairFrequencyOverlapN6
import Q484.JointCrystal.PairDirectionDiffN6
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
theorem pairFrequencyMatrixN6 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (candidate : Fin k × β → BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (ρ M δ ε : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (total : ρ + (J₀ : ℝ) * M ^ J₀ * ((d:ℝ)*δ*m) ≤ ε)
    (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad) :
    let z := fun (r : Fin k × β) (u : BoundedFrequency d m) (g : G) =>
      τ (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K)
    let v := fun (r : Fin k × β) (u : BoundedFrequency d m) =>
      U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ))
    (∀ r u, ∀ g ∉ skipped r u, ∀ α : Fin d → ℕ, Q484.Smooth.jetDegree α < J₀ →
      ‖τ (candidate r u g α) - z r u g *
        (∏ j, v r u j ^ (α j) / ((α j).factorial : ℂ))‖ ≤ ρ) →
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
  intro z v localBound bound overlap
  refine pairFrequencyOverlapN6 τ χ phase hq U₀ candidate ρ M ((d:ℝ)*δ*m) ε hM
    (by positivity) hε total skipped budget localBound bound ?_
  intro r s u g hr hs
  obtain ⟨hz,hd⟩ := overlap r s u g hr hs
  exact ⟨hz, pairDirectionDiffN6 U₀ r.1 s.1 u hd⟩
#print axioms pairFrequencyMatrixN6
end Q484.MovingCompare
