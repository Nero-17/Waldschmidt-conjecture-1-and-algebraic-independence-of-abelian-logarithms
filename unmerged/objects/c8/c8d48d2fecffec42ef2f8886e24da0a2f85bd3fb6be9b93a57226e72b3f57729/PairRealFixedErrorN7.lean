import Q484.JointCrystal.PairRealFamilyN7
import Q484.JointCrystal.PairDiscSupportN7
open Filter Topology
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.FourierCut Q484.Smooth Q484.Readout
open Q484.Quant Q484.Mixed Q484.MovingCompare Q484.Height Q484.Arch Q484.General Q484.Stopping
open Q484.CompareFull Q484.Local Q484.Tensor Q484.Criterion Q484.Spectral Matrix
variable {F : Type} [Field F] [NumberField F] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealFixedErrorN7 {k₀ m₀ J₀ bad : ℕ} {Copies : Type} [Fintype Copies]
    (τ : F →ₐ[ℚ] ℂ) (ζ : F) (hζ : ζ ^ N = 1)
    (h₀ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ₀ : G → G →* Fˣ)
    (chars : ∀ y z : G, (χ₀ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (a : BoundedFrequency d m₀ → G → (Fin d → ℕ) → F)
    (f : BoundedFrequency d m₀ → G → (Fin d → ℂ) → ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    {r R B : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hrR : r < R) (hB : 0 ≤ B)
    (hs : ∀ u g, g ∉ skipped → ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (a u g α) * ∏ j, ξ j ^ α j) (f u g ξ)) :
    let err := fun (u : BoundedFrequency d m₀) (g : G) (ξ : Fin d → ℂ) =>
      f u g ξ - ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) g.toAdd) *
        Complex.exp (∑ j, (V *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)
    (∀ u g, g ∉ skipped → ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun t : ℂ => err u g (t • v)) (Metric.ball 0 R)) →
    (∀ u g, g ∉ skipped → ∀ ξ, ‖ξ‖ ≤ r → ‖err u g ξ‖ ≤ B) →
      (∀ (s : Fin k₀ × Copies) u, ∃ A D : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (productJet J₀ (a u)).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
            (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J₀ s u + A + D ∧
        A.rank ≤ bad ∧ (∀ i : JetIndex d J₀ × G, i.2 ∉ skipped → ∀ j, A i j = 0) ∧
        ∀ i j, ‖D i j‖ ≤ B / r^J₀) := by
  intro err hd hb
  have hz : ζ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (NeZero.ne N)] at hζ
    exact zero_ne_one hζ
  have hstd : τ ζ = ZMod.stdAddChar (1 : ZMod N) := by
    by_cases hN : N = 1
    · subst N
      have hone : ζ = 1 := by simpa using hζ
      rw [hone, map_one, Subsingleton.elim (1 : ZMod 1) 0, AddChar.map_zero_eq_one]
    · haveI : Fact (1 < N) := ⟨by have := NeZero.ne N; omega⟩
      rw [← shiftStandard, ZMod.val_one, pow_one, h₀]
  obtain ⟨χ,hχ,split⟩ := pairDiscSupportN7 (k := k₀) (β := Copies) τ (Units.mk0 ζ hz) hstd
    (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)) (fun _ _ => rfl) V a f skipped budget
    hr hr' hrR hB hs hd hb
  have he : χ = χ₀ := by
    funext x
    apply MonoidHom.ext
    intro y
    apply Units.ext
    rw [hχ, Units.val_pow_eq_pow_val, chars]
    <;> rfl
  subst χ
  exact split

#print axioms pairRealFixedErrorN7
end Q484.JointCrystal
