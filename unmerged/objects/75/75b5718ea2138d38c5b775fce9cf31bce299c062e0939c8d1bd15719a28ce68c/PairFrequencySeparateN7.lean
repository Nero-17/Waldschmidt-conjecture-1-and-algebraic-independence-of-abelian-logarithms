import Q484.JointCrystal.PairFrequencyBlockN6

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
theorem pairFrequencySeparateN7 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (candidate : Fin k × β → BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (ε : ℝ) (hε : 0 ≤ ε)
    (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad) :
    let z := fun (r : Fin k × β) (u : BoundedFrequency d m) (g : G) =>
      τ (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K)
    let v := fun (r : Fin k × β) (u : BoundedFrequency d m) =>
      U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ))
    (∀ r u, ∀ g ∉ skipped r u, ∀ α : Fin d → ℕ, Q484.Smooth.jetDegree α < J₀ →
      ‖τ (candidate r u g α) - z r u g *
        (∏ j, v r u j ^ (α j) / ((α j).factorial : ℂ))‖ ≤ ε) →
    (∀ i b c u, ∀ g ∉ skipped (i,b) u, g ∉ skipped (i,c) u →
      z (i,b) u g = z (i,c) u g) →
    ∃ a : Fin k → BoundedFrequency d m → G → (Fin d → ℕ) → K,
      (∀ i u g, (a i u g = 0 ∧ ∀ b, g ∈ skipped (i,b) u) ∨
        ∃ b, g ∉ skipped (i,b) u ∧ a i u g = candidate (i,b) u g) ∧
    ∀ (r : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a r.1 u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro z v localBound overlap
  classical
  have pick : ∀ i u g, ∃ f : (Fin d → ℕ) → K,
      (f = 0 ∧ ∀ b, g ∈ skipped (i,b) u) ∨
      ∃ b, g ∉ skipped (i,b) u ∧ f = candidate (i,b) u g := by
    intro i u g
    by_cases h : ∃ b, g ∉ skipped (i,b) u
    · obtain ⟨b,hb⟩ := h
      exact ⟨_,Or.inr ⟨b,hb,rfl⟩⟩
    push_neg at h
    exact ⟨0,Or.inl ⟨rfl,h⟩⟩
  choose a ha using pick
  refine ⟨a,ha,?_⟩
  rintro ⟨i,b⟩ u
  have good : ∀ g ∉ skipped (i,b) u, ∀ α : Fin d → ℕ, Q484.Smooth.jetDegree α < J₀ →
      ‖τ (a i u g α) - z (i,b) u g *
        (∏ j, v (i,b) u j ^ (α j) / ((α j).factorial : ℂ))‖ ≤ ε := by
    intro g hg α hα
    rcases ha i u g with h | ⟨c,hc,he⟩
    · exact (hg (h.2 b)).elim
    rw [he, overlap i b c u g hg hc]
    exact localBound (i,c) u g hc α hα
  obtain ⟨A,E,eqn,hr,he⟩ := physicalRegister_split J₀ τ.toRingHom (a i u)
    (z (i,b) u) (v (i,b) u) (skipped (i,b) u) hε good
  exact ⟨A,E,eqn,hr.trans (budget (i,b) u),he⟩

#print axioms pairFrequencySeparateN7
end Q484.MovingCompare
