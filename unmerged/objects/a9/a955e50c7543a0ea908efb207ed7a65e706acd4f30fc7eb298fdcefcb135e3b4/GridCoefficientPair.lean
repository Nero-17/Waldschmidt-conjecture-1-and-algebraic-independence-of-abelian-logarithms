import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.MixedFull.MixedGridPolynomial
import Q484.MixedFull.MixedTrimArch
import Q484.MixedFull.MarkedWeightHeight
import Q484.QuantFull.CorrectedJoint
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division Q484.HeightGrid MvPolynomial
open Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem gridCoefficientPair {n dim d J N cut : ℕ} [NeZero N]
    {T Ω K F : Type} [Fintype T] [DecidableEq T] [Field K] [Field F]
    [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (ζ : FullGrid (Fin n ⊕ T) N → T → Fˣ) (χ : Ω → T → ℤ) (t : Fin d)
    (trim : Matrix (JetIndex d J × FullGrid (Fin n ⊕ T) N)
      (JetIndex d J × FullGrid (Fin n ⊕ T) N) F)
    {A B R H G limit : ℝ} (hA : 0 ≤ A)
    (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ B)
    (htrim : ∀ (σ : F →+* ℂ) k j, ‖σ (trim k j)‖ ≤ R)
    (ht : jointEnvelope (fun z => ∃ i j, trim i j = z) G) :
    let P₀ := fun (u : Ω) (y : FullGrid (Fin n ⊕ T) N) (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe) C D label y cut J (q u) j
    (∀ u (σ : F →+* ℂ) y j, (∑ i, j i) ≤ J → ∀ m, ‖σ ((P₀ u y j).coeff m)‖ ≤ A) →
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (P₀ u y j).coeff m = z) H →
    let P := fun u y (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C D label y cut (max J (∑ i, j i)) (q u) j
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
  intro P₀ ha hj P D₁ Y W Q raw bound H₂ budget
  have eq (u : Ω) (y : FullGrid (Fin n ⊕ T) N) (j : Fin d → ℕ) (h : (∑ i, j i) ≤ J) :
      P u y j = P₀ u y j := mixedGridPolynomial_max _ _ _ _ _ _ _ _ _ _ h
  have hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁ := by
    intro u y j h
    rw [eq u y j h]
    exact mixedGridPolynomial_degree _ _ _ _ _ _ _ _ _ _
  have hw := fun (u : Ω) (i : Fin d) => (gridWeightAbs ιe (χ u) i).trans (hχ u)
  have hr : ∀ y : FullGrid (Fin n ⊕ T) N, y.1.val ≤ N := fun y => y.1.isLt.le
  refine ⟨hw,hp,?_,?_⟩
  · refine mixedTrimArch (cut := cut) ιe (fun y : FullGrid (Fin n ⊕ T) N => y.1.val) ζ χ t P trim hA hr hζ hχ hp ?_ htrim budget
    intro u σ y j h m
    rw [eq u y j h]
    exact ha u σ y j h m
  · have hP : jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧
        ∃ m, (P u y j).coeff m = z) H := by
      refine hj.mono ?_ le_rfl
      rintro _ ⟨u,y,j,h,m,rfl⟩
      exact ⟨u,y,j,h,m,by rw [eq u y j h]⟩
    exact (correctedJoint J cut N 1 B (Real.log (max 1 B)) (fun y : FullGrid (Fin n ⊕ T) N => y.1.val) ζ χ t W
      (NeZero.pos N) hr hζ hχ (fun u y i => markedWeight_degree _ _ _ _)
      (markedWeightHeight F (Fin n) B χ t (fun u (_ : FullGrid (Fin n ⊕ T) N) =>
        gridWeight ιe (χ u)) hχ (fun u _ i => hw u i)) P D₁ H hp hP trim G ht).2

#print axioms gridCoefficientPair
end Q484.QuantTheta
