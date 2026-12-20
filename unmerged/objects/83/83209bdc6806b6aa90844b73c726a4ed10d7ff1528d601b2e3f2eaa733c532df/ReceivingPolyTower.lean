import Q484.QuantFull.ReceivingPolyCosts
import Q484.QuantFull.GridTupleMarked
import Q484.MixedFull.PolyGridJets
import Q484.MixedFull.TrueVectorJoint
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

theorem receivingPolyTower {n dim d : ℕ}
    {T K : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K] [Algebra K ℂ]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (S a j) = D a (C.coord j)) →
    ∃ (b b' : ℕ) (HZ HZ' : ℝ), 0 ≤ HZ ∧ 0 ≤ HZ' ∧
    ∀ {J N cut m : ℕ} [NeZero N] [Fintype (BoundedFrequency d m)] {F : Type} [Field F] [Algebra K F] [NumberField F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : BoundedFrequency d m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (goodArch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (r : ℕ) (Hq B₀ : ℝ),
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple e C label 0 y i = z) B₀) →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp Hq) →
    0 ≤ B₀ →
    (∀ (w : InfinitePlace F) s z, goodArch (s,w) z → rowHeight C 0 pureLabel z (w.embedding : F →+* ℂ) ≤ Real.exp B₀) →
    let aa := polyGridBits (mixedGridArchBound ρ dim d cut J r b Hq HZ B₀)
    let P := fun u y (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C (fun a => D a) label y cut (max J (∑ i, j i)) (q u) j
    let D₁ := 2 * (cut + J) + cut
    let ζ := fun y : FullGrid (Fin n ⊕ T) N => (label y.2.1).2.toMul
    let χ := fun u : BoundedFrequency d m => sourceTorusFreq ιe u
    let t := ιe.symm (.inl ())
    let B := (Fintype.card T : ℝ) * m
    let P₁ := fun u y => jetConvolution (P u y) (fun k =>
      (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) (torusJet
        (pureColumnValue e label y) (pureColumnFreq e ιe u)
        (fun i => (pureColumnWeight e ιe u i : F)) k))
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
    ∀ (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (_ : ¬p ∣ N)
      (R : ℝ) (s : ℕ) (cost recv arch : ℝ)
      (sample : Finset (FullGrid (Fin n ⊕ T) N))
      (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop),
    let bad₀ := fun v => markedBad (T := T) (fun s => ok (s,v))
    let bad' := fun v => markedBad (T := T) (fun s => goodArch (s,v))
    sample.Nonempty → sample.card = ⌈R^31⌉₊^2 →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad₀ l).card ≤ s) →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad' l).card ≤ s) →
    ∀ (B₁ : ℝ) (H₁ : FinitePlace F → ℝ),
    (∀ v, 0 ≤ H₁ v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) →
    (∀ (v : FinitePlace F) s z, ok (s,v) z →
      ∀ (keep : chartKeep C 0 pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (H₁ v)) →
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ B₁) →
    let HP := 2 * zeroDiscHeight ρ dim d cut J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d (cut+J) r b' Hq HZ') +
      B₁ * ((cut+J+(r+(cut+J)*b') : ℕ) : ℝ) + Real.log (J.factorial : ℝ)
    ∀ (δ Hrec M : ℝ), 0 ≤ M → 0 < δ → δ ≤ 1 →
    let G := max 1 Hrec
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
    (∀ w u k, ‖embed w ((q u).coeff k)‖ ≤ M) →
    let H := max 0 height
    let aMax := polyGridBits size
    let Braw := polyGridBits (M * G ^ r / δ ^ (cut+J))
    let BP := polyGridBits ((2:ℝ)^Braw * (p:ℝ)^J)
    let BQ := polyGridBits ((p:ℝ)^(cut+J+J))
    let Hbudget := HP / Real.log 2 + BP + (H₂ / Real.log 2 + BQ) + aMax
    let L := ⌈(ballThreshold F + sample.card * H) / Real.log 2⌉₊
    let A := (2*(s:ℝ)+2)*((sample.card:ℝ)+s+1)
    ((L:ℝ) + Hbudget + s*(sample.card:ℝ)^2 + A) * Real.log 2 ≤ cost →
    max (L:ℝ) (BP+BQ+s*(sample.card:ℝ)^2) ≤ recv →
    aMax + A ≤ arch →
    jetRowCosts p place J (fun u y j a => (jetConvolution (P₁ u y) (Q u y) j).coeff a)
      R s cost recv arch := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,b',HZ,HZ',hG,hG',rows⟩ := receivingPolyCosts e ιe C D S hS
  refine ⟨b,b',HZ,HZ',hG,hG',?_⟩
  intro J N cut m _ _ F _ _ _ label q pureLabel hl goodArch r Hq B₀ hd hc hx hpA hB hY aa P D₁
  intro ζ χ t B P₁ W Q bound H₂ loss height size₀ size
  intro p _ place _ _ hn R s cost recv arch sample ok bad₀ bad' hs hp hf ha B₁ H₁ hH hN hb hcost₁ HP
  intro δ Hrec M hM hd₀ hd₁ G L₀ _ _ _ _ _ params good ep ctrl hD τ σ hσ embed hrec hq
  intro H aMax Braw BP BQ Hbudget L A hcost hrecv harch
  let bad := fun v : InfinitePlace F =>
    Finset.univ.filter (fun z : FullGrid (Fin n) N => ¬ ∃ s, goodArch (s,v) z)
  have hcoord := gridTupleMarked e C label pureLabel hl (fun v s => ok (s,v)) H₁ B₁ hH hcost₁ hN hb
  refine rows (J := J) (cut := cut) label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB ?_
    p place hn R s cost recv arch sample bad₀ hs hp.ge hf ?_ B₁ hcoord δ G M hM hd₀ hd₁
    (le_max_left _ _) ?_ hq hcost hrecv harch
  · intro v z hz
    have hh : ∃ s, goodArch (s,v) z := by
      by_contra hnot
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnot⟩)
    obtain ⟨s,hs⟩ := hh
    exact hY v s z hs
  · intro v x
    refine le_trans (Finset.card_le_card ?_) (ha v x)
    intro y hy
    obtain ⟨_,a,ha⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,a,fun hg => (Finset.mem_filter.mp ha).2 ⟨a.isSome,hg⟩⟩⟩
  · refine polyGridJets ctrl hD τ p place σ hσ e label bad₀ ?_
    intro w y hy keep i t
    let S₁ := fun z : E.ambientPoints F => ∀ hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ‖embed w (sectionValue C.U (C.coord t) z.toMul.left hz)‖ ≤ Hrec
    refine trueVectorProject e C 0 label pureLabel hl y S₁ ?_ keep i (keep i)
    intro r hkeep j _
    have hr : ok (r.isSome,w.val) (mixedHeightProj r y) := by
      by_contra hnot
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hnot⟩)
    simp only [Prod.fst_zero,ite_self] at hkeep ⊢
    exact hrec w _ _ hr hkeep j t

#print axioms receivingPolyTower
end Q484.QuantTheta
