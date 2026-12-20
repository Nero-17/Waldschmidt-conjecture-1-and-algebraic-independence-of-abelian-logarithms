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
theorem pairFrequencyChoiceN6 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (candidate : Fin k × β → BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (δ η ε : ℝ) (hε : 0 ≤ ε) (total : δ + η ≤ ε)
    (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad) :
    let target := fun (r : Fin k × β) (u : BoundedFrequency d m) (g : G) (α : Fin d → ℕ) =>
       τ (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K) *
       (∏ j, (U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ))) j ^ (α j) / ((α j).factorial : ℂ))
    (∀ r u, ∀ g ∉ skipped r u, ∀ α, Q484.Smooth.jetDegree α < J₀ →
      ‖τ (candidate r u g α) - target r u g α‖ ≤ δ) →
    (∀ r s u, ∀ g ∉ skipped r u, g ∉ skipped s u → ∀ α, Q484.Smooth.jetDegree α < J₀ →
      ‖target r u g α - target s u g α‖ ≤ η) →
    ∃ a : BoundedFrequency d m → G → (Fin d → ℕ) → K,
      (∀ u g, (a u g = 0 ∧ ∀ r, g ∈ skipped r u) ∨
        ∃ r, g ∉ skipped r u ∧ a u g = candidate r u g) ∧
    ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro target localBound overlap
  classical
  have pick : ∀ u g, ∃ b : (Fin d → ℕ) → K,
      (b = 0 ∧ ∀ r, g ∈ skipped r u) ∨
      ∃ r, g ∉ skipped r u ∧ b = candidate r u g := by
    intro u g
    let S := Finset.univ.filter (fun r => g ∉ skipped r u)
    by_cases h : S.Nonempty
    · obtain ⟨r,hr⟩ := h
      exact ⟨candidate r u g, Or.inr ⟨r,(Finset.mem_filter.mp hr).2,rfl⟩⟩
    · refine ⟨0, Or.inl ⟨rfl,fun r => ?_⟩⟩
      by_contra hr
      exact h ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
  choose a ha using pick
  refine ⟨a,ha,pairFrequencyBlockN6 τ χ phase hq U₀ a ε hε skipped budget ?_⟩
  intro r u g hg α hα
  rcases ha u g with h | ⟨s,hs,he⟩
  · exact (hg (h.2 r)).elim
  rw [he]
  exact (norm_sub_le_norm_sub_add_norm_sub (τ (candidate s u g α)) (target s u g α) (target r u g α)).trans
    ((add_le_add (localBound s u g hs α hα) (overlap s r u g hs hg α hα)).trans total)
#print axioms pairFrequencyChoiceN6
end Q484.MovingCompare


