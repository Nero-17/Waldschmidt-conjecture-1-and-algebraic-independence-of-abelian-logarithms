import Q484.CompareFull.AlphabetLocalized
import Q484.CompareFull.TransportLetters

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {k d N : ℕ} [NeZero N] {β G K : Type} [Fintype β] [DecidableEq β]
    [Field K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (h₀ : (Fin k → Fin d) → K)
    (χ₀ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* ℂˣ)
    (hχ : ∀ r a b, (χ r a b : ℂ) = τ (χ₀ r a b : K))
    (κ : (ZMod N)ˣ) (hζ : τ ζ = ZMod.stdAddChar κ.val)
include hχ hζ

local notation "letters" => (singleLetters (RetainedBox full m J) (Subtype P) left
    (jetRight χ₀ q full J J₀ (movingDirection β h₀) ζ P m))
local notation "directionMatrix" => (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
    (fullDirectionMatrix β (fun i => τ (h₀ i))))

theorem actualRight (l : SingleAlphabet (Fin k × β) d m)
    (hl : ¬ Sum.elim (fun _ => True) (fun _ => False) l) :
    let s := Sum.elim (fun _ => (0 : ℤ)) (fun a : UnitSign => a.val) l
    (letters l).map τ = globalBlocks (fun x : Subtype P =>
      globalJet full m J J₀ (fun i j => (s : ℂ) * directionMatrix i j)
        χ (ZMod.stdAddChar κ.val ^ s) q x.val) := by
  rcases l with p | a
  · exact (hl trivial).elim
  · exact transport_field_right τ full m J J₀ (movingDirection β h₀) χ₀ ζ q a.val
      χ hχ κ hζ (P := P) (movingDirection β (fun i => τ (h₀ i)))
      (fun i j => congrArg (fun A => A i j) (movingDirection_map β h₀ τ))

theorem actualRightNormalized
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    {P' : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop}
    [DecidableEq (Subtype P')]
    (p : Subtype P ≃ Subtype P') (hp : ∀ x, (p x).val = globalRelabel κ g.val x.val)
    (l : SingleAlphabet (Fin k × β) d m)
    (hl : ¬ Sum.elim (fun _ => True) (fun _ => False) l) :
    let s := Sum.elim (fun _ => (0 : ℤ)) (fun a : UnitSign => a.val) l
    let f := p.symm.prodCongr (Equiv.refl ((RetainedBox full m J × (Fin k × β → G)) ×
      (Fin k × β → JetIndex d J₀)))
    ((letters l).submatrix f f).map τ = globalBlocks (fun x : Subtype P' =>
      globalJet full m J J₀ (fun i j => (s : ℂ) * directionMatrix i j)
        χ (ZMod.stdAddChar (1 : ZMod N) ^ s) (globalFrequencies κ (↑g⁻¹) q) x.val) := by
  intro s f
  change ((letters l).map τ).submatrix f f = _
  rw [actualRight P full m J J₀ left h₀ χ₀ ζ q τ χ hχ κ hζ l hl]
  exact transport_right full m J J₀ (fun i j => (s : ℂ) * directionMatrix i j) χ κ g q s p hp

#print axioms actualRight
#print axioms actualRightNormalized
end Q484.CompareFull
