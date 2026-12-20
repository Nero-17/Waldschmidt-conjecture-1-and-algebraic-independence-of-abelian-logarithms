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

theorem gridPolynomialCosts {n dim d : ℕ}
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
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (bad : InfinitePlace F → Finset (FullGrid (Fin n) N))
    (r : ℕ) (Hq B₀ : ℝ),
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, mixedGridTuple e C label y i = z) B₀) →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp Hq) →
    0 ≤ B₀ →
    (∀ w z, z ∉ bad w → rowHeight C 0 pureLabel z (w.embedding : F →+* ℂ) ≤ Real.exp B₀) →
    ∀ (aa : ℝ), mixedGridArchBound ρ dim d cut J r b Hq HZ B₀ ≤ (2:ℝ)^aa →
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
    let loss := Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))
    let height := mixedGridWordCost ρ dim d cut J r b Hq HZ B₀ +
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) + loss + H₂ + loss
    let size₀ := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * ((2:ℝ)^aa*(max 1 (m:ℝ))^J))
    let size := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (size₀*bound))
    ∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
      (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})]
      (R : ℝ) (s : ℕ) (cost recv arch : ℝ),
    GridBudget p place J P₁ Q (fun l => mixedHeightBad (bad l)) height size R s cost recv arch →
    jetRowCosts p place J (fun u y j a => (jetConvolution (P₁ u y) (Q u y) j).coeff a)
      R s cost recv arch := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,HZ,hG,rows⟩ := gridRowVector e ιe C D S hS
  refine ⟨b,HZ,hG,?_⟩
  intro J N cut m _ Ω F _ _ _ _ label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB hY aa hAA P D₁
  intro freq ζ χ t B hζ hχ P₁ W Q bound H₂ loss height size₀ size
  intro Base _ _ _ p _ place _ _ R s cost recv arch data
  obtain ⟨hp,hj,ha⟩ := rows (J := J) (cut := cut) label q pureLabel hl bad r Hq B₀
    hd hc hx hpA hB hY aa hAA
  let bad' := fun l => mixedHeightBad (T := T) (bad l)
  obtain ⟨hj₁,ha₁⟩ := pureColumnRow e ιe label freq P bad' hp hj ha
  have hp₁ : ∀ u y j, (∑ i, j i) ≤ J → (P₁ u y j).totalDegree ≤ D₁ :=
    fun u y => pureColumn_degree e ιe (freq u) label y (P u y) (hp u y)
  obtain ⟨hj₂,ha₂⟩ := polyRowBounds (cut := cut) ιe (fun y : FullGrid (Fin n ⊕ T) N => y.1.val)
    ζ χ t (fun y => y.1.isLt.le) hζ hχ P₁ bad' hp₁ hj₁ ha₁
  exact gridBudgetCosts p place J P₁ Q bad' height size R s cost recv arch data hj₂ ha₂

#print axioms gridPolynomialCosts
end Q484.QuantTheta
