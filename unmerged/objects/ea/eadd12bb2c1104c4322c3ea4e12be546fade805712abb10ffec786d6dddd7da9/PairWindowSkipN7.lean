import Q484.JointCrystal.PairWindowRowsN7
import Q484.JointCrystal.PairWindowBudgetN7

namespace Q484.JointCrystal
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Corners Q484.Compression
open Q484.Readout Q484.Arch Q484.MovingCompare Q484.CompareFull Q484.Tensor
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {Γ β K : Type} [Fintype β] [DecidableEq β] [Field K] [NumberField K]
    {d N k₁ J₀ m₀ : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairWindowSkipN7 (R : ℕ) (skipped : Finset G)
    (π : Γ → G ≃ G) (h : skipped.card * R ^ 8 ≤ Fintype.card G)
    (ψ : Γ → K →+* ℂ) (χ₀ : G → G →* Kˣ)
    (q : Γ → G → Fin d → ZMod N) (hq : ∀ g, Function.Bijective (q g))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (U : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {ε : ℝ} (hε : 0 ≤ ε)
    (outside : ∀ g (a : Fin k₁ × β) u (i : JetIndex d J₀ × G),
      i.2 ∉ skipped.map (π g).symm.toEmbedding → ∀ j,
      ‖ψ g (U u i j) - frequencyIdeal (ψ g) (fun _ => χ₀) (fun _ => q g)
        (fun _ => hq g) (fun _ => M) J₀ a u i j‖ ≤ ε) :
    let bad := skipped.card
    let bad₀ := Fintype.card (JetIndex d J₀) * skipped.card
    bad * R ^ 8 ≤ Fintype.card G ∧
    bad₀ ≤ bad * (jetIndices d J₀).card ∧
    ∀ g (a : Fin k₁ × β) u, ∃ H E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (U u).map (ψ g) = frequencyIdeal (ψ g) (fun _ => χ₀) (fun _ => q g)
        (fun _ => hq g) (fun _ => M) J₀ a u + H + E ∧
      H.rank ≤ bad₀ ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro bad bad₀
  obtain ⟨hb,hr,rows⟩ := pairWindowRowsN7 d J₀ R skipped π h
  refine ⟨hb,hr,?_⟩
  intro g a u
  let T := frequencyIdeal (ψ g) (fun _ : Fin k₁ × β => χ₀) (fun _ => q g)
    (fun _ => hq g) (fun _ => M) J₀ a u
  let D := (U u).map (ψ g) - T
  let E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ :=
    Matrix.of fun i j => if i.2 ∈ skipped.map (π g).symm.toEmbedding then 0 else D i j
  refine ⟨D - E, E, ?_, (rows g).2.2 _ ?_, ?_⟩
  · change (U u).map (ψ g) = T + (D - E) + E
    unfold D
    abel
  · intro i hi j
    simp only [Matrix.sub_apply, E, Matrix.of_apply, ite_eq_right hi, sub_self]
  · intro i j
    by_cases hi : i.2 ∈ skipped.map (π g).symm.toEmbedding
    · simpa only [E, Matrix.of_apply, ite_eq_left hi, norm_zero] using hε
    simp only [E, Matrix.of_apply, ite_eq_right hi]
    exact outside g a u i hi j

#print axioms pairWindowSkipN7
end Q484.JointCrystal

