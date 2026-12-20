import Q484.JointCrystal.PairDiscErrorN7
import Q484.JointCrystal.PairCharacterExactN7
open Filter Topology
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
theorem pairDiscPhysicalN7 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (F : BoundedFrequency d m → G → (Fin d → ℂ) → ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    {r R B : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hrR : r < R) (hB : 0 ≤ B)
    (hs : ∀ u g, g ∉ skipped → ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (a u g α) * ∏ j, ξ j ^ α j) (F u g ξ)) :
    let E := fun (u : BoundedFrequency d m) (g : G) (ξ : Fin d → ℂ) =>
      F u g ξ - ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) (label g)) *
        Complex.exp (∑ j, (V *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)
    (∀ u g, g ∉ skipped → ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun t : ℂ => E u g (t • v)) (Metric.ball 0 R)) →
    (∀ u g, g ∉ skipped → ∀ ξ, ‖ξ‖ ≤ r → ‖E u g ξ‖ ≤ B) →
    ∃ χ : G → G →* Kˣ, (∀ b g, (χ b g : Kˣ) = ζ ^ (dotProduct (label b) (label g)).val) ∧
    ∀ (s : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ) (fun _ => label) (fun _ => label.bijective) (fun _ => V) J₀ s u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ B / r^J₀ := by
  intro E hd hb
  refine pairCharacterExactN7 (k:=k) (β:=β) τ ζ hζ label hm (fun _ => V) V a
    (B / r^J₀) (by positivity) (fun _ _ => skipped) (fun _ _ => budget)
    (fun _ _ _ _ => rfl) ?_
  intro u g hg α hα
  obtain ⟨_,hx⟩ := hg
  have he := pairDiscErrorN7 (fun j => τ (a u g j)) (F u g)
    (ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) (label g)))
    (V *ᵥ (fun i => -(u.val i : ℂ))) hr hrR (hs u g hx) (hd u g hx) (hb u g hx) α
  exact he.trans (div_le_div_of_nonneg_left hB (by positivity)
    (pow_le_pow_of_le_one hr.le hr' (Nat.le_of_lt hα)))

#print axioms pairDiscPhysicalN7
end Q484.MovingCompare

