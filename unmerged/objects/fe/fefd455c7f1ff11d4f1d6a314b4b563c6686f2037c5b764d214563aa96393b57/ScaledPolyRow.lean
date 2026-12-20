import Q484.QuantFull.ReceivingPolyTower
import Q484.QuantFull.PolyTowerGrowth
import Q484.MixedFull.TrueFiniteDyadic
open Filter Q484.Scales
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.FourierCut Q484.Arch Q484.TangentBase Q484.General
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division MvPolynomial
open NumberField Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.CompareFull Q484.MovingCompare IsDedekindDomain
open scoped NumberField Fin.CommRing

theorem scaledPolyRow {seq aux : ℕ → ℕ} (scale : PaperScale seq aux) (d₀ w s p : ℕ) [Fact p.Prime] (δ Hrec : ℝ) (hd₀ : 0 < δ) (hd₁ : δ ≤ 1) {n dim d : ℕ}
    {T K : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K] [Algebra K ℂ]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (S a j) = D a (C.coord j)) →
    ∀ᶠ j in atTop,
    let m := seq j
    let J := jetOrder m
    let R := smoothR m
    ∀ (prec : ℝ), (m : ℝ) ≤ prec → prec ≤ (m : ℝ)^2 →
    ∀ (b₀ : ℕ), 6*(d₀+w+50)+131 ≤ b₀ →
    let cut := ⌈42*prec⌉₊
    let r := ⌊(m:ℝ)*R^(d₀+3)⌋₊
    let Hq := 2*((m:ℝ)*R^(d₀+3))
    ∀ {N : ℕ} [NeZero N] [Fintype (BoundedFrequency d m)] {F : Type} [Field F] [Algebra K F] [NumberField F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : BoundedFrequency d m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (goodArch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (B₀ : ℝ), B₀ ≤ R^w →
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple e C label 0 y i = z) B₀) →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp Hq) →
    0 ≤ B₀ →
    (∀ (w : InfinitePlace F) s z, goodArch (s,w) z → rowHeight C 0 pureLabel z (w.embedding : F →+* ℂ) ≤ Real.exp B₀) →
    let P := fun u y (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C (fun a => D a) label y cut (max J (∑ i, j i)) (q u) j
    let ζ := fun y : FullGrid (Fin n ⊕ T) N => (label y.2.1).2.toMul
    let χ := fun u : BoundedFrequency d m => sourceTorusFreq ιe u
    let t := ιe.symm (.inl ())
    let P₁ := fun u y => jetConvolution (P u y) (fun k =>
      (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) (torusJet
        (pureColumnValue e label y) (pureColumnFreq e ιe u)
        (fun i => (pureColumnWeight e ιe u i : F)) k))
    let W := fun u => markedWeight (Fin n) (χ u) t (fun i => (gridWeight ιe (χ u) i : F))
    let Q := fun u (y : FullGrid (Fin n ⊕ T) N) =>
      correctedTorusJet (Fin n) y.1.val N (ζ y) (χ u) t (W u) cut
    ∀ (place : Ideal (𝓞 K)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (_ : ¬p ∣ N) (_ : Real.log (N:ℝ) ≤ R^2) (_ : ballThreshold F ≤ (m:ℝ)*R^w)
      (sample : Finset (FullGrid (Fin n ⊕ T) N))
      (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop),
    let bad₀ := fun v => markedBad (T := T) (fun s => ok (s,v))
    let bad' := fun v => markedBad (T := T) (fun s => goodArch (s,v))
    sample.Nonempty → sample.card = ⌈R^31⌉₊^2 →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad₀ l).card ≤ s) →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad' l).card ≤ s) →
    ∀ (B₁ : ℝ) (H₁ : FinitePlace F → ℝ),
    B₁ ≤ R^w → (∀ v, 0 ≤ H₁ v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) →
    (∀ (v : FinitePlace F) s z, ok (s,v) z →
      ∀ (keep : chartKeep C 0 pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (H₁ v)) →
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ B₁) →
    ∀ (bits : ℕ), (bits:ℝ) ≤ (m:ℝ)*R^(d₀+3) →
    ∀ {L₀ : Type} [NontriviallyNormedField L₀] [CompleteSpace L₀] [IsUltrametricDist L₀]
      [CharZero L₀] [Algebra K L₀] {params : E.parameters (Fin n)} {good : chartGood params}
      {ep : (Fin n → L₀) → E.ambientPoints L₀},
    jetControl E params good ep C Hrec δ →
    SectionDirectionsL (E := E) C params good (fun i => D i) →
    ∀ (τ : F →ₐ[K] ℂ) (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L₀),
    (∀ v a, ‖σ v a‖ = ‖algebraMap F (receiveField F p place v) a‖) →
    let embed := fun w : ↥(receivingPlaces F place) =>
      algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
    (∀ w s y, ok (s,w.val) y → ∀ (keep : chartKeep C 0 pureLabel y) j t,
      ‖embed w (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel y j).toMul.left (keep j))‖ ≤ Hrec) →
    (∀ (v : FinitePlace F) u k, v ((q u).coeff k) ≤ (v ((2:F)^bits))⁻¹) →
    let limit := prec * R^(b₀-1)
    jetRowCosts p place J (fun u y j a => (jetConvolution (P₁ u y) (Q u y) j).coeff a)
      R s limit limit limit := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,b',HZ,HZ',hG,hG',rows⟩ := receivingPolyTower e ιe C D S hS
  filter_upwards [polyTowerGrowth ρ T scale dim d n d₀ w b b' p s
    (Fact.out : p.Prime).pos hG hG' hd₀ Hrec] with j hj
  intro m J R prec hprec hprec' b₀ hb₀ cut r Hq N _ _ F _ _ _ label q pureLabel hl goodArch B₀ hB₀
  intro hd hc hx hpA hB hY P ζ χ t P₁ W Q place _ _ hn hlog hball sample ok bad₀ bad'
  intro hs hp hf ha B₁ H₁ hB₁ hH hN hb hcost₁ bits hbits L₀ _ _ _ _ _ params good ep ctrl hD τ σ hσ
  intro embed hrec hq limit
  obtain ⟨hcost,hrecv,harch⟩ := hj prec hprec hprec' N bits B₀ B₁ (ballThreshold F)
    (NeZero.pos N) hlog hbits hB₀ hB₁ hball b₀ hb₀
  rw [← hp] at hcost hrecv harch
  refine rows (J := J) (cut := cut) label q pureLabel hl goodArch r Hq B₀ hd hc hx hpA hB hY
    p place hn R s limit limit limit sample ok hs hp hf ha B₁ H₁ hH hN hb hcost₁
    δ Hrec ((2:ℝ)^bits) (by positivity) hd₀ hd₁ ctrl hD τ σ hσ hrec ?_ hcost hrecv harch
  intro v z k
  exact receiveFiniteDyadic p place ((receivingIndex F place).symm v) (fun w => hq w z k)

#print axioms scaledPolyRow
end Q484.QuantTheta
