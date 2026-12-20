import Q484.QuantFull.GridReadyCoordinates
import Q484.MixedFull.SampleNumerics
import Q484.Local.ReceiveRatio
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.QuantTheta
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division MvPolynomial
open NumberField Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.CompareFull Q484.MovingCompare IsDedekindDomain
open scoped NumberField Fin.CommRing

noncomputable def polyGridBits (x : ℝ) := Real.log (max 1 x) / Real.log 2

theorem polyGridBits_nonneg (x : ℝ) : 0 ≤ polyGridBits x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem polyGridBits_le (x : ℝ) : x ≤ (2 : ℝ)^polyGridBits x := by
  rw [polyGridBits,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  exact le_max_right _ _

theorem polyGridMeasured {n dim d : ℕ}
    {T K : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (S a j) = D a (C.coord j)) →
    ∃ (b b' : ℕ) (HZ HZ' : ℝ), 0 ≤ HZ ∧ 0 ≤ HZ' ∧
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
    let aa := polyGridBits (mixedGridArchBound ρ dim d cut J r b Hq HZ B₀)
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
      (sample : Finset (FullGrid (Fin n ⊕ T) N))
      (bad₀ : FinitePlace F → Finset (FullGrid (Fin n ⊕ T) N)),
    sample.Nonempty → ⌈R^31⌉₊^2 ≤ sample.card →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad₀ l).card ≤ s) →
    (∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ mixedHeightBad (bad l)).card ≤ s) →
    ∀ (B₁ : ℝ),
    (∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ B₁) ∧
      ∀ v y, y ∉ bad₀ v → ∀ i, v (mixedGridTuple e C label y i) ≤ Real.exp (f v)) →
    let HP := 2 * zeroDiscHeight ρ dim d cut J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d (cut+J) r b' Hq HZ') +
      B₁ * ((cut+J+(r+(cut+J)*b') : ℕ) : ℝ) + Real.log (J.factorial : ℝ)
    ∀ (δ G M : ℝ), 0 ≤ M → 0 < δ → δ ≤ 1 → 1 ≤ G →
    let embed := fun w : ↥(receivingPlaces F place) =>
      algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
    (∀ w y, y ∉ bad₀ w.val →
      ∀ (keep : mixedKeep C (fun i => (gridBlock 0 label y (i.map e)).1))
        (j : Option (Fin dim)) (t : ρ) (k : Fin n → ℕ),
        ‖embed w (sectionJet C (fun i => D i) (gridBlock 0 label y (j.map e)).1
          (keep j) (C.coord t) k)‖ * δ ^ (∑ i, k i) ≤ G) →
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
  obtain ⟨b,b',HZ,HZ',hG,hG',rows⟩ := gridReadyCoordinates e ιe C D S hS
  refine ⟨b,b',HZ,HZ',hG,hG',?_⟩
  intro J N cut m _ Ω F _ _ _ _ label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB hY aa P D₁
  intro freq ζ χ t B hζ hχ P₁ W Q bound H₂ loss height size₀ size
  intro p _ place _ _ hn R s cost recv arch sample bad₀ hs hp hf ha B₁ hcoord HP
  intro δ G M hM hd₀ hd₁ hG₀ embed hjet hq H aMax Braw BP BQ Hbudget L A hcost hrecv harch
  obtain ⟨hb,hA,hcst,hc',hr',ha'⟩ :=
    sampleNumerics sample.card s (ballThreshold F + sample.card * H) Hbudget (BP+BQ)
      aMax cost recv arch (polyGridBits_nonneg _) hcost hrecv harch
  refine rows (J := J) (cut := cut) label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB hY aa
    (polyGridBits_le _) freq ζ χ t B hζ hχ p place hn R s cost recv arch sample ⌈R^31⌉₊ L
    bad₀ H (fun _ => aMax) A Hbudget aMax hs hp (Nat.le_ceil _) hf ha (le_max_left _ _)
    hb hA hcst (le_max_right _ _) (fun _ => polyGridBits_le _) (fun _ => polyGridBits_nonneg _)
    (fun _ => le_rfl) B₁ hcoord BP BQ Braw δ G M (polyGridBits_nonneg _) (polyGridBits_nonneg _)
    hd₀ hd₁ hG₀ (fun w y _ => receiveRatio F p place ((receivingIndex F place).symm w) y.1.val N hn) hjet hq ?_
    (polyGridBits_le _) (polyGridBits_le _) ?_ hc' hr' ha'
  · intro u
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG₀ (hd u)) hM)
      (pow_nonneg hd₀.le _)).trans (polyGridBits_le _)
  · have heq : coefficientCost ∅ (fun _ : FinitePlace F => 0) (fun _ => aMax) = aMax := by
      unfold coefficientCost
      rw [Finset.sum_empty,zero_add,← Finset.sum_mul,infinite_weight_normalized,one_mul]
    rw [heq]
    exact le_rfl

#print axioms polyGridMeasured
end Q484.Mixed
