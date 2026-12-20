import Q484.JointCrystal.PairFrequencyMatrixN6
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
theorem pairFrequencyExactN7 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (Z : Fin k → BoundedFrequency d m → Fin d → K)
    (hz : ∀ r u j, τ (Z r u j) = (U₀ r *ᵥ (fun i => -(u.val i : ℂ))) j)
    (label : G → Fin d → ZMod N)
    (pairing : ∀ r b g, τ (χ r b g : K) = ZMod.stdAddChar (dotProduct (phase r b) (label g)))
    (M δ ε : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (total : (J₀ : ℝ) * M ^ J₀ * ((d:ℝ)*δ*m) ≤ ε)
    (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad)
    (bound : ∀ r u j, ‖τ (Z r u j)‖ ≤ M)
    (close : ∀ r s u, ∀ g ∉ skipped r u, g ∉ skipped s u →
      ∀ i j, ‖U₀ r.1 i j - U₀ s.1 i j‖ ≤ δ) :
    ∃ a : BoundedFrequency d m → G → (Fin d → ℕ) → K,
    ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom χ phase hq (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  let c := fun (r : Fin k × β) (u : BoundedFrequency d m) (g : G) (α : Fin d → ℕ) =>
    (globalShiftChar (χ r) (phase r) (hq r) (fun i => -(u.val i : ZMod N)) g : K) *
    ∏ j, Z r.1 u j ^ α j / ((α j).factorial : K)
  have aux := pairFrequencyMatrixN6 τ χ phase hq U₀ c 0 M δ ε hM hδ hε
    (by rw [zero_add]; exact total) skipped budget
  dsimp only at aux
  have char (r : Fin k × β) (v : Fin d → ZMod N) (g : G) :
      τ (globalShiftChar (χ r) (phase r) (hq r) v g : K) =
        ZMod.stdAddChar (dotProduct v (label g)) := by
    unfold globalShiftChar
    rw [pairing]
    let e := Equiv.ofBijective (phase r) (hq r)
    have he : phase r (e.symm v) = v := e.apply_symm_apply v
    rw [he]
  obtain ⟨a,_,ha⟩ := aux (by
    intro r u g _ α _
    simp only [c,map_mul,map_prod,map_div₀,map_pow,map_natCast,hz,sub_self,norm_zero,le_refl])
    (by intro r u j; rw [← hz]; exact bound _ _ _)
    (by intro r s u g hr hs; exact ⟨(char r _ g).trans (char s _ g).symm,close r s u g hr hs⟩)
  exact ⟨a,ha⟩
#print axioms pairFrequencyExactN7
end Q484.MovingCompare
