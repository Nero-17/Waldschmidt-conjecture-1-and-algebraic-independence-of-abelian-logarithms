import Q484.QuantFull.GridBudget
import Q484.QuantFull.GridRowVector
import Q484.QuantFull.PureColumnRow
import Q484.QuantFull.PureReceive
import Q484.QuantFull.PolyRowBounds
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division MvPolynomial
open NumberField Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.CompareFull Q484.MovingCompare IsDedekindDomain
open scoped NumberField Fin.CommRing

theorem gridPairGlobal {n dim d : ℕ}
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
    ∀ {J N cut m : ℕ} [NeZero N] {Ω F : Type} [Fintype Ω] [Field F] [Algebra K F] [NumberField F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (r : ℕ) (Hq B₀ : ℝ),
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    jointEnvelope (K := F) (fun z => ∃ y i, mixedGridTuple e C label y i = z) B₀ →
    let P := fun u y (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C (fun a => D a) label y cut (max J (∑ i, j i)) (q u) j
    let D₁ := 2 * (cut + J) + cut
    ∀ (freq : Ω → BoundedFrequency d m) (ζ : FullGrid (Fin n ⊕ T) N → T → Fˣ)
      (χ : Ω → T → ℤ) (t : Fin d) (B : ℝ),
    (∀ y i, (ζ y i : F)^N = 1) → (∀ u, (∑ i, |(χ u i : ℝ)|) ≤ B) →
    let P₁ := fun u y => jetConvolution (P u y) (fun k =>
      (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) (torusJet
        (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
        (fun i => (pureColumnWeight e ιe (freq u) i : F)) k))
    let W := fun u => markedWeight (Fin n) (χ u) t (fun i => (gridWeight ιe (χ u) i : F))
    let Q := fun u (y : FullGrid (Fin n ⊕ T) N) =>
      correctedTorusJet (Fin n) y.1.val N (ζ y) (χ u) t (W u) cut
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)))
    let loss := Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))
    let height := 2 * mixedGridWordCost ρ dim d cut J r b Hq HZ B₀ +
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) + loss
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ a, (P₁ u y j).coeff a = z) height ∧
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ a, (Q u y j).coeff a = z) H₂ := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,HZ,hG,hZ⟩ := mixedOtherWBounds e (mixedDirectionIndex e ιe) S
  refine ⟨b,HZ,hG,?_⟩
  intro J N cut m _ Ω F _ _ _ _ label q r Hq B₀ hd hc hx P D₁
  intro freq ζ χ t B hζ hχ P₁ W Q H₂ loss height
  obtain ⟨he,hw,hwA⟩ := hZ F
  constructor
  · have eq (u : Ω) (y : FullGrid (Fin n ⊕ T) N) (j : Fin d → ℕ) (h : (∑ i, j i) ≤ J) :
        P u y j = mixedGridPolynomial e (mixedDirectionIndex e ιe) C (fun a => D a)
          label y cut J (q u) j := mixedGridPolynomial_max _ _ _ _ _ _ _ _ _ _ h
    have h := mixedGridWordEnvelope e (mixedDirectionIndex e ιe) C label cut J q D S hS
      r b Hq HZ B₀ hd he hc hw hx
    let pure := fun u y k => (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) (torusJet
        (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
        (fun i => (pureColumnWeight e ιe (freq u) i : F)) k)
    refine jetConvolutionEnvelope (J := J) P pure D₁ 0
      (2 * mixedGridWordCost ρ dim d cut J r b Hq HZ B₀)
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) ?_
      (fun _ _ _ _ => by simp [pure]) (h.mono ?_ le_rfl) ?_
    · intro u y j hj
      rw [eq u y j hj]
      exact mixedGridPolynomial_degree _ _ _ _ _ _ _ _ _ _
    · rintro _ ⟨u,y,j,hj,a,rfl⟩
      exact ⟨u,y,j,hj,a,by rw [eq u y j hj]⟩
    · apply jointWithZero (pureColumnJoint e ιe label m J)
      rintro _ ⟨u,y,k,hk,a,rfl⟩
      simp only [pure,coeff_C]
      split
      · exact Or.inr ⟨freq u,y,k,hk,rfl⟩
      · exact Or.inl rfl
  · exact correctedTorusJetEnvelope J cut N 1 B (Real.log (max 1 B))
      (fun y : FullGrid (Fin n ⊕ T) N => y.1.val) ζ χ t (fun u _ => W u)
      (NeZero.pos N) (fun y => y.1.isLt.le) hζ hχ (fun _ _ _ => markedWeight_degree _ _ _ _)
      (markedWeightHeight F (Fin n) B χ t (fun u (_ : FullGrid (Fin n ⊕ T) N) =>
        gridWeight ιe (χ u)) hχ (fun u _ i => (gridWeightAbs ιe (χ u) i).trans (hχ u)))

#print axioms gridPairGlobal
end Q484.QuantTheta
