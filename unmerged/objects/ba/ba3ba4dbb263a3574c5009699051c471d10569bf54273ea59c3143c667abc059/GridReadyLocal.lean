import Q484.QuantFull.GridPolynomialCosts
import Q484.MixedFull.PolyFinitePairLocal
import Q484.QuantFull.PureReceive
import Q484.MixedFull.MixedGridGauss
import Q484.MixedFull.CorrectedTorusReceive
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division MvPolynomial
open NumberField Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.CompareFull Q484.MovingCompare IsDedekindDomain
open scoped NumberField Fin.CommRing

private theorem localRowFilter {α : Type} (s : Finset α) (p : α → Prop)
    {d₁ d₂ : DecidablePred p} {n : ℕ}
    (h : (@Finset.filter α p d₁ s).card ≤ n) : (@Finset.filter α p d₂ s).card ≤ n := by
  have h' : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  exact h

theorem gridReadyLocal {n dim d : ℕ}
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
    ∀ (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (_ : ¬p ∣ N)
      (R : ℝ) (s : ℕ) (cost recv arch : ℝ)
      (sample : Finset (FullGrid (Fin n ⊕ T) N)) (p₀ L : ℕ)
      (bad₀ : FinitePlace F → Finset (FullGrid (Fin n ⊕ T) N))
      (H : ℝ) (a : InfinitePlace F → ℝ) (A Hbudget aMax : ℝ),
    sample.Nonempty → p₀^2 ≤ sample.card → R^31 ≤ (p₀:ℝ) →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad₀ l).card ≤ s) →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ mixedHeightBad (bad l)).card ≤ s) →
    0 ≤ H → ballThreshold F + sample.card * H ≤ L * Real.log 2 →
    0 ≤ A → 1 + s * (((sample.card : ℝ)+1)^s * (((sample.card : ℝ)+1)^s + 1)) ≤ (2 : ℝ) ^ A →
    height ≤ H → (∀ l, size ≤ (2:ℝ)^a l) → (∀ w, 0 ≤ a w) → (∀ v, a v ≤ aMax) →
    ∀ (HP : ℝ),
    (∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ HP) ∧
      ∀ v u y, y ∉ bad₀ v → ∀ k, (∑ i, k i) ≤ J → ∀ m, v ((P₁ u y k).coeff m) ≤ Real.exp (f v)) →
    ∀ (BP BQ Braw δ G M : ℝ), 0 ≤ BP → 0 ≤ BQ → 0 < δ → δ ≤ 1 → 1 ≤ G →
    let embed := fun w : ↥(receivingPlaces F place) =>
      algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
    (∀ w y, y ∉ bad₀ w.val → ‖embed w ((y.1.val : F) / N)‖ ≤ 1) →
    (∀ w y, y ∉ bad₀ w.val →
      ∀ (keep : mixedKeep C (fun i => (gridBlock 0 label y (i.map e)).1))
        (j : Option (Fin dim)) (t : ρ) (k : Fin n → ℕ),
        ‖embed w (sectionJet C (fun i => D i) (gridBlock 0 label y (j.map e)).1
          (keep j) (C.coord t) k)‖ * δ ^ (∑ i, k i) ≤ G) →
    (∀ w u k, ‖embed w ((q u).coeff k)‖ ≤ M) →
    (∀ u, M * G ^ (q u).totalDegree / δ ^ (cut+J) ≤ (2 : ℝ)^Braw) →
    (2:ℝ)^Braw * (p:ℝ)^J ≤ (2:ℝ)^BP → (p:ℝ)^(cut+J+J) ≤ (2:ℝ)^BQ →
    HP / Real.log 2 + BP + (H₂ / Real.log 2 + BQ) +
      coefficientCost ∅ (fun _ : FinitePlace F => 0) a ≤ Hbudget →
    (L + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ s) / Real.log 2 + A) * Real.log 2 ≤ cost →
    max ((2 : ℝ)^L) ((2 : ℝ)^(BP+BQ) * (sample.card.factorial : ℝ)^s) ≤ (2:ℝ)^recv →
    (2:ℝ)^aMax + s * (((sample.card:ℝ)+1)^s * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^s + 1)) ≤ (2:ℝ)^arch →
    jetRowCosts p place J (fun u y j a => (jetConvolution (P₁ u y) (Q u y) j).coeff a)
      R s cost recv arch := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,HZ,hG,rows⟩ := gridPolynomialCosts e ιe C D S hS
  refine ⟨b,HZ,hG,?_⟩
  intro J N cut m _ Ω F _ _ _ _ label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB hY aa hAA P D₁
  intro freq ζ χ t B hζ hχ P₁ W Q bound H₂ loss height size₀ size
  intro p _ place _ _ hn R s cost recv arch sample p₀ L bad₀ H a A Hbudget aMax
  intro hs hp hp' hf ha hh hb hA hcst hH hsize haa hmax HP he BP BQ Braw δ G M hBP hBQ hd₀ hd₁ hG₀
  intro embed hxy hjet hq hraw hP hQ hbudget hcost hrecv harch
  refine rows (J := J) (cut := cut) label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB hY aa hAA
    freq ζ χ t B hζ hχ p place R s cost recv arch ?_
  have he' : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (Q u y k).coeff m = z) H₂ := by
    exact correctedTorusJetEnvelope J cut N 1 B (Real.log (max 1 B))
      (fun y : FullGrid (Fin n ⊕ T) N => y.1.val) ζ χ t (fun u _ => W u)
      (NeZero.pos N) (fun y => y.1.isLt.le) hζ hχ (fun _ _ _ => markedWeight_degree _ _ _ _)
      (markedWeightHeight F (Fin n) B χ t (fun u (_ : FullGrid (Fin n ⊕ T) N) =>
        gridWeight ιe (χ u)) hχ (fun u _ i => (gridWeightAbs ιe (χ u) i).trans (hχ u)))
  have hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad₀ w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖embed w ((P₁ u i k).coeff m)‖ ≤ (2 : ℝ)^BP := by
    intro w u y hy j hj k
    let v := (receivingIndex F place).symm w
    refine (pureColumn_coeff_receive p place v e ιe (freq u) label y (P u y) ((2:ℝ)^Braw)
      ?_ j hj k).trans hP
    intro j hj k
    exact mixedGridPolynomial_gauss p place v e (mixedDirectionIndex e ιe) C (fun i => D i)
      label y cut J (q u) j hj Braw hd₀ hd₁ hG₀ (hxy w y hy) (hjet w y hy) (hq w u) (hraw u) k
  have hr' : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad₀ w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖embed w ((Q u i k).coeff m)‖ ≤ (2 : ℝ)^BQ := by
    intro w u y _ j hj k
    exact (correctedTorusJet_receive p place ((receivingIndex F place).symm w) y.1.val cut hn
      (ζ y) (hζ y) (χ u) t (gridWeight ιe (χ u)) j hj k).trans hQ
  obtain ⟨b₁,f,g,hb₀,hbgt,hrate,fr,fp,fq⟩ := polyFinitePairLocal p place P₁ Q bad₀ HP BP H₂ BQ
    hBP hBQ he hr he' hr' a
  refine ⟨sample,p₀,L,bad₀,H,b₁,a,A,Hbudget,BP+BQ,aMax,f,g,hH,hsize,hs,hp,hp',?_,?_,hh,hb,
    hA,hcst,hb₀,haa,fun s => (hbgt s).trans hbudget,hrate,hmax,hcost,hrecv,harch,fr,fp,fq⟩
  · intro l x
    exact localRowFilter sample (fun y => x+y ∈ bad₀ l) (hf l x)
  · intro l x
    exact localRowFilter sample (fun y => x+y ∈ mixedHeightBad (bad l)) (ha l x)
#print axioms gridReadyLocal
end Q484.QuantTheta
