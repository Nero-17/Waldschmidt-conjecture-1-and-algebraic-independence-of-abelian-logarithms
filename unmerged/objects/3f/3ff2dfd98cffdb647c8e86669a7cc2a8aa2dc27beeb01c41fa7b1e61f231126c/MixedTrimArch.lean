import Q484.MixedFull.CorrectedGridArch
import Q484.MixedFull.CorrectedArch

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Arch Q484.ChartPhysical MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem mixedTrimArch {I T F Ω G : Type} [Fintype I] [Fintype T] [Field F] [NumberField F]
    [DecidableEq I] [DecidableEq T] [Fintype G] [DecidableEq G]
    {d J cut D N : ℕ} [NeZero N] (e : Fin d ≃ Letter (I ⊕ T))
    (row : G → ℕ) (ζ : G → T → Fˣ) (χ : Ω → T → ℤ) (t : Fin d)
    (P : Ω → G → (Fin d → ℕ) → MvPolynomial (I ⊕ T) F)
    (trim : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    {A B R limit : ℝ} (hA : 0 ≤ A)
    (hr : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ B)
    (hp : ∀ u y k, (∑ t, k t) ≤ J → (P u y k).totalDegree ≤ D)
    (hP : ∀ u (σ : F →+* ℂ) y k, (∑ t, k t) ≤ J → ∀ m, ‖σ ((P u y k).coeff m)‖ ≤ A)
    (htrim : ∀ (σ : F →+* ℂ) k j, ‖σ (trim k j)‖ ≤ R) :
    let bound := (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^Fintype.card (I ⊕ T) *
        ((((cut : ℝ)+1)^Fintype.card (I ⊕ T) * (((cut : ℝ)+1) * (max 1 B)^cut)) *
          (2 ^ Fintype.card (I ⊕ T) * max 1 B)^J))
    let Q := fun u y k => correctedTorusJet I (row y) N (ζ y) (χ u) t
      (markedWeight I (χ u) t (fun i => (gridWeight e (χ u) i : F))) cut k
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    (Fintype.card (JetIndex d J × G) : ℝ) *
        ((Fintype.card (JetIndex d (J+1)) : ℝ) * (((D : ℝ)+1)^Fintype.card (I ⊕ T) * (A*bound)) * R) ≤
        (2:ℝ)^limit →
    ∀ u (σ : F →+* ℂ) i j m,
      ‖σ (((raw u * trim.map (C : F →+* MvPolynomial (I ⊕ T) F)) i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  intro bound Q raw budget u σ i j m
  have hb : 0 ≤ bound := by unfold bound; positivity
  exact (productJetTrimArch P Q trim hA hb hp hP
    (fun v τ y => correctedGridArch τ e (row y) N (ζ y) (χ v) t cut J B
      (NeZero.pos N) (hr y) (hζ y) (hχ v)) htrim u σ i j m).trans budget

#print axioms mixedTrimArch
end Q484.Mixed

