import Q484.JointCrystal.PairRealFamilyN7
import Q484.JointCrystal.PairDiscSupportN7
open Filter Topology
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper Q484.FourierCut Q484.Smooth Q484.Readout
open Q484.Quant Q484.Mixed Q484.MovingCompare Q484.Height Q484.Arch Q484.General Q484.Stopping
open Q484.CompareFull Q484.Local Q484.Tensor Q484.Criterion Q484.Spectral Matrix
variable {S L F : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealFamilyErrorN7 {k₀ m₀ J₀ bad : ℕ} {Copies : Type} [Fintype Copies] (h : Fin d ≃ Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (ζ : Fˣ) (hζ : (ζ : F) ^ N = 1)
    (h₀ : τ (ζ : F) = Complex.exp (2 * Real.pi * Complex.I / N))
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
    ∃ χ₀ : G → G →* Fˣ, Function.Injective χ₀ ∧
      (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
      (∀ x y : G, χ₀ x y = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      (∀ {k m : ℕ} {β : Type} [Fintype β] (J : ℕ)
        (V : Matrix (Fin d) (Fin d) ℂ) (r : Fin k × β) (u : BoundedFrequency d m),
        frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
          (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J r u =
        globalShiftLetter J (fun y : G =>
          realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N y.toAdd)) (-u.val))
          (V *ᵥ (fun i => -(u.val i : ℂ)))) ∧
      (∀ (s : Fin k₀ × Copies) u, ∃ A D : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (productJet J₀ (a u)).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
            (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J₀ s u + A + D ∧
        A.rank ≤ bad ∧ (∀ i : JetIndex d J₀ × G, i.2 ∉ skipped → ∀ j, A i j = 0) ∧
        ∀ i j, ‖D i j‖ ≤ B / r^J₀) ∧
      ∀ g : F ≃ₐ[L] F,
      (∃ κ : (ZMod N)ˣ, (orbitEmbedding τ g).toRingHom (ζ : F) = ZMod.stdAddChar κ.val ∧
        (orbitEmbedding τ g).toRingHom (ζ : F) =
          Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val) ∧
      ∀ κ : (ZMod N)ˣ, (orbitEmbedding τ g).toRingHom (ζ : F) = ZMod.stdAddChar κ.val →
      ∀ (y : G) (t : Fin d → ℤ),
      let R := manyNodeBoxMatrix N h (ρ g)
      realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N
        (curveBoxTransport R.val R.isUnit y.toAdd))) t =
        (orbitEmbedding τ g).toRingHom
          (globalShiftChar χ₀ (curveBoxDual R.val R.isUnit κ)
            (curveBoxDual_bijective R.val R.isUnit κ) (fun i => (t i : ZMod N)) y : F) := by
  intro err hd hb
  obtain ⟨χ₀,hinj,hmul,hp,mode,hall⟩ := pairRealFamilyN7 h ρ τ ζ hζ h₀
  have hstd := (pairRealIdentityN7 h ρ τ ζ hζ h₀).2.2.2.1
  obtain ⟨χ,hχ,split⟩ := pairDiscSupportN7 (k := k₀) (β := Copies) τ ζ hstd
    (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)) (fun _ _ => rfl) V a f skipped budget
    hr hr' hrR hB hs hd hb
  have he : χ = χ₀ := by
    funext x
    apply MonoidHom.ext
    intro y
    exact (hχ x y).trans (hp x y).symm
  subst χ
  exact ⟨χ₀,hinj,hmul,hp,mode,split,hall⟩

#print axioms pairRealFamilyErrorN7
end Q484.JointCrystal

