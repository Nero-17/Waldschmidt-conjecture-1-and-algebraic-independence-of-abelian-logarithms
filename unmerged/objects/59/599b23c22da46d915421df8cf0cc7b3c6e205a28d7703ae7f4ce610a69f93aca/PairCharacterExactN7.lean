import Q484.JointCrystal.PairFrequencyPhysicalN6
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
theorem pairCharacterExactN7 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K) (ε : ℝ)
    (hε : 0 ≤ ε) (skipped : Fin k × β → BoundedFrequency d m → Finset G)
    (budget : ∀ r u, Fintype.card (JetIndex d J₀) * (skipped r u).card ≤ bad)
    (hV : ∀ r u, ∀ g ∉ skipped r u,
      U₀ r.1 *ᵥ (fun i => -(u.val i : ℂ)) = V *ᵥ (fun i => -(u.val i : ℂ)))
    (good : ∀ u g, (∃ r, g ∉ skipped r u) → ∀ α : Fin d → ℕ, Q484.Smooth.jetDegree α < J₀ →
      ‖τ (a u g α) -
       ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) (label g)) *
       (∏ j, (V *ᵥ (fun i => -(u.val i : ℂ))) j ^ (α j) / ((α j).factorial : ℂ))‖ ≤ ε) :
    ∃ χ : G → G →* Kˣ, (∀ b g, (χ b g : Kˣ) = ζ ^ (dotProduct (label b) (label g)).val) ∧
    ∀ (r : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ) (fun _ => label) (fun _ => label.bijective) (fun b => U₀ b.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  have hp (t : ZMod N) : τ ((ζ ^ t.val : Kˣ) : K) = ZMod.stdAddChar t := by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ]
    have aux (n : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ n = ZMod.stdAddChar (n : ZMod N) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
    rw [aux, ZMod.natCast_zmod_val]
  let χ : G → G →* Kˣ := fun b =>
    { toFun := fun g => ζ ^ (dotProduct (label b) (label g)).val
      map_one' := by
        have h : label 1 = 0 := by simpa using (hm 1 1).symm
        simp [h]
      map_mul' := by
        intro x y
        apply Units.ext
        apply (show Function.Injective (fun t : K => τ t) from τ.injective)
        dsimp only
        rw [Units.val_mul, map_mul τ, hp, hp, hp, hm x y, dotProduct_add, AddChar.map_add_eq_mul] }
  refine ⟨χ, fun _ _ => rfl, ?_⟩
  exact pairFrequencyPhysicalN6 τ (fun _ : Fin k × β => χ) (fun _ => label)
    (fun _ => label.bijective) U₀ label (fun _ b g => hp (dotProduct (label b) (label g)))
    V a ε hε skipped budget hV good

#print axioms pairCharacterExactN7
end Q484.MovingCompare


