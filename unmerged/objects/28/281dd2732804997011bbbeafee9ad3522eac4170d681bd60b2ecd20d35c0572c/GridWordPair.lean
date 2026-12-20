import Q484.QuantFull.GridCoefficientPair
import Q484.MixedFull.MixedGridArchRows
import Q484.MixedFull.MixedGridWordEnvelope
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division Q484.HeightGrid MvPolynomial
open Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem gridWordPair {n dim d : ℕ}
    {T K : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (S a j) = D a (C.coord j)) →
    ∃ (b : ℕ) (HZ : ℝ), 0 ≤ HZ ∧
    ∀ {J N cut : ℕ} [NeZero N] {Ω F : Type} [Field F] [Algebra K F] [NumberField F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (ζ : FullGrid (Fin n ⊕ T) N → T → Fˣ) (χ : Ω → T → ℤ) (t : Fin d)
    (trim : Matrix (JetIndex d J × FullGrid (Fin n ⊕ T) N)
      (JetIndex d J × FullGrid (Fin n ⊕ T) N) F)
    {B R G limit : ℝ}
    (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ B)
    (htrim : ∀ (σ : F →+* ℂ) k j, ‖σ (trim k j)‖ ≤ R)
    (ht : jointEnvelope (fun z => ∃ i j, trim i j = z) G),
    ∀ (r : ℕ) (Hq B₀ : ℝ),
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    jointEnvelope (K := F) (fun z => ∃ y i, mixedGridTuple e C label y i = z) B₀ →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp Hq) →
    0 ≤ B₀ →
    (∀ (ψ : F →+* ℂ) (y : FullGrid (Fin n ⊕ T) N),
      let Y := fun i : Option (Fin dim) => (gridBlock 0 label y (i.map e)).1
      ∀ (hy : mixedKeep C Y) i j, ‖ψ (sectionValue C.U (C.coord j)
        (Y i).toMul.left (hy i))‖ ≤ Real.exp B₀) →
    let A := mixedGridArchBound ρ dim d cut J r b Hq HZ B₀
    let H := 2 * mixedGridWordCost ρ dim d cut J r b Hq HZ B₀
    let P := fun u y (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C (fun a => D a) label y cut (max J (∑ i, j i)) (q u) j
    let D₁ := 2 * (cut + J) + cut
    let Y := JetIndex d J × FullGrid (Fin n ⊕ T) N
    let W := fun u (_ : FullGrid (Fin n ⊕ T) N) =>
      markedWeight (Fin n) (χ u) t (fun i => (gridWeight ιe (χ u) i : F))
    let Q := fun u (y : FullGrid (Fin n ⊕ T) N) =>
      correctedTorusJet (Fin n) y.1.val N (ζ y) (χ u) t (W u y) cut
    let raw := fun u => productJet J (fun y => Q484.Mixed.jetConvolution (P u y) (Q u y))
    let bound := (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^Fintype.card (Fin n ⊕ T) *
        ((((cut : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (((cut : ℝ)+1) * (max 1 B)^cut)) *
          (2 ^ Fintype.card (Fin n ⊕ T) * max 1 B)^J))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)))
    (Fintype.card Y : ℝ) * ((Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (A*bound)) * R) ≤ (2:ℝ)^limit →
    (∀ u i, |(gridWeight ιe (χ u) i : ℝ)| ≤ B) ∧
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁) ∧
    (∀ u (σ : F →+* ℂ) i j m,
      ‖σ (((raw u * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F)) i j).coeff m)‖ ≤ (2:ℝ)^limit) ∧
    jointEnvelope (K := F) (fun z => ∃ u i j m,
      ((raw u * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F)) i j).coeff m = z)
      (H + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)) + G + Real.log ((Fintype.card Y : ℝ) + 1)) := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,HZ,hG,hZ⟩ := mixedOtherWBounds e (mixedDirectionIndex e ιe) S
  refine ⟨b,HZ,hG,?_⟩
  intro J N cut _ Ω F _ _ _ label q ζ χ t trim B R G limit hζ hχ htrim ht r Hq B₀ hd hc hx hpA hB hY A H
  obtain ⟨he,hw,hwA⟩ := hZ F
  have hA : 0 ≤ A := by
    unfold A mixedGridArchBound
    dsimp only
    positivity
  refine gridCoefficientPair (cut := cut) (J := J) (H := H) (limit := limit) e ιe C
    (fun a => D a) label q ζ χ t trim hA hζ hχ htrim ht ?_ ?_
  · intro u ψ y j _ m
    exact mixedGridPolynomial_arch e (mixedDirectionIndex e ιe) C label y cut J q
      D S hS r b Hq HZ B₀ hd he hc hw hpA hwA hG hB ψ (hY ψ y) u j m
  · exact mixedGridWordEnvelope e (mixedDirectionIndex e ιe) C label cut J q
      D S hS r b Hq HZ B₀ hd he hc hw hx

#print axioms gridWordPair
end Q484.QuantTheta
