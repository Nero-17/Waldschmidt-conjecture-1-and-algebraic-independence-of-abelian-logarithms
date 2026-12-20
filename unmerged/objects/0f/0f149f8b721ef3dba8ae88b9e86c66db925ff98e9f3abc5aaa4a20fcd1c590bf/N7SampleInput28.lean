import Q484.HeightFull.N7FullJoint27
import Q484.HeightFull.N7CorrectedSource23
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} 
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
open Q484.Mixed Q484.Smooth NumberField IsDedekindDomain Q484.Readout Q484.Criterion
open scoped NumberField
set_option maxRecDepth 8192
open Q484.QuantTheta Q484.CompareFull Q484.ReceivingFull Q484.Spread Q484.PositiveSection Q484.ChartPhysical
theorem n7SampleInput28 {c₀ g₂ : L}
    (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c₀ g₂)
    :
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∀ {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
      {U₀ : Type} {R : ℝ}
      (ok : (Fin d → ZMod N) → Prop)
      (keep : Multiplicative (Fin d → ZMod N) → Prop)
      (except : U₀ → Finset (Multiplicative (Fin d → ZMod N)))
      (hnum : ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)))
      (hkeep : ∀ u y, y ∉ except u → ok y.toAdd ∧ keep y),
    ∀ (nonzero : (Fin d → ZMod N) → Prop) (hzeroRows : ∀ z, ok z → nonzero z),
    ∀ (norm : ∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z),
    ∀ [Fintype U₀] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
      (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(q : ℤ)})]
      (fw : complexBallApproximation F) (hR : 0 ≤ R) {J : ℕ} {costU recv arch : ℝ}
      {T : Type} [Fintype T] [DecidableEq T] {n dim m : ℕ}
      (enc : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      {ρ : Type} [Fintype ρ] {base : fieldSource L ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (Q : vectorPoints E T F) (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (freq : U₀ → BoundedFrequency d m)
    (polys : U₀ → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (okF : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (okA : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (rows : Finset (FullGrid (Fin n ⊕ T) N)) (count : ℕ) (hs : rows.Nonempty)
    (hf : ∀ v (x : (FullGrid (Fin n ⊕ T) N)), (rows.filter fun y => x+y ∈ markedBad (T := T) (fun t => okF (t,v))).card ≤
      (Fintype.card T+1)*(2*count))
    (har : ∀ v (x : (FullGrid (Fin n ⊕ T) N)), (rows.filter fun y => x+y ∈ markedBad (T := T) (fun t => okA (t,v))).card ≤
      (Fintype.card T+1)*(2*count)),
    let address := (gridEncoding ιe N).symm
    let sample := rows.map (gridEncoding ιe N).toEquiv.toEmbedding
    letI := (sectionConstants C).toAlgebra
    let h := mixedDirectionIndex enc ιe
    ∀ (D : Fin n → Derivation L Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ L),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let Z := fun a u => MvPolynomial.map (algebraMap L F) (mixedOtherW enc h P a u)
    ∀ (degP degZ : ℕ) (heightP G B₀ : ℝ) (boundA G₁ : ℝ)
      (heightF : FinitePlace F → ℝ),
    (∀ u, (polys u).totalDegree ≤ degP) →
    (∀ t j, (Z t j).totalDegree ≤ degZ) →
    jointEnvelope (K := F) (fun z => ∃ u a, (polys u).coeff a = z) heightP →
    jointEnvelope (K := F) (fun z => ∃ t j a, (Z t j).coeff a = z) G →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple enc C label Q y i = z) B₀) →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((polys u).coeff m)‖ ≤ Real.exp heightP) →
    (∀ (φ : F →+* ℂ) t j m, ‖φ ((Z t j).coeff m)‖ ≤ Real.exp G) →
    0 ≤ G → 0 ≤ boundA →
    (∀ (v : InfinitePlace F) (degZ : Bool) z, okA (degZ,v) z →
      rowHeight C (if degZ then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp boundA) →
    (∀ v, 0 ≤ heightF v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (heightF v)) →
    (∀ (v : FinitePlace F) (s : Bool) z, okF (s,v) z →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (heightF v)) →
    (∀ s, coefficientCost s heightF (fun _ => 0) ≤ G₁) →
    let a := fun u (y : (FullGrid (Fin n ⊕ T) N)) => letterCoeff (polys u) (mixedCoordinates enc h C (fun i => D i)
      ((y.1.val : F) / N) (fun j => (gridBlock Q label y (j.map enc)).1))
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => okF (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => okA (t,v))
    let H := trueVectorCost ρ dim d J degP degZ heightP G B₀
    let deg := degP+J*degZ
    let archBound := Real.log (Fintype.card (JetIndex d (J+1)) : ℝ) +
      (max 0 (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d J degP degZ heightP G) +
        boundA * (deg:ℝ) + Real.log (((deg:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))) +
        J * Real.log (max 1 (m:ℝ)))
    let reg := (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d J degP degZ heightP G + heightP) +
      G₁ * deg + Real.log (J.factorial : ℝ) + archBound
    let torusBase := fun u y => torusJet (pureColumnValue enc label y) (pureColumnFreq enc ιe (freq u))
      (fun i => (pureColumnWeight enc ιe (freq u) i : F))
    let baseJet := fun u i => Q484.Mixed.jetConvolution (a u (address i)) (torusBase u (address i))
    let finiteBad := fun v => Finset.univ.filter fun i => address i ∈ bad v
    let complexBad := fun v => Finset.univ.filter fun i => address i ∈ bad' v

    let c := (Fintype.card T+1)*(2*count)
    let H₁ := H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) +
      Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)
    ∃ rate : FinitePlace F → ℝ, (∀ v, 0 ≤ rate v) ∧ 0 ≤ archBound ∧
      (∀ s, coefficientCost s rate (fun _ => archBound) ≤ reg) ∧
    ∀ (x : T → Fˣ) (degreeRow : (Fin d → ZMod N) → ℕ) (y : (Fin d → ZMod N) → T → Fˣ)
    (χ : U₀ → T → ℤ) (weights : U₀ → Fin d → ℤ)
    (hN : 0 < N) (hrow : ∀ i, degreeRow i ≤ N) (hy : ∀ i t, (y i t : F)^N = (x t : F)^degreeRow i)
    {U V H₀ : ℝ} (hU : 0 ≤ U) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ U)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ V)
    (f₀ : FinitePlace F → ℝ) (baseJet₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ l, 0 ≤ f₀ l) (ha₀ : ∀ l, 0 ≤ baseJet₀ l) (hcost : ∀ v, coefficientCost v f₀ baseJet₀ ≤ H₀)
    (hfin : ∀ (l : FinitePlace F) t, l (x t : F) ≤ Real.exp (f₀ l) ∧ l ((x t : F)⁻¹) ≤ Real.exp (f₀ l))
    (harch : ∀ (l : InfinitePlace F) t, ‖l.embedding (x t : F)‖ ≤ Real.exp (baseJet₀ l) ∧
      ‖l.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (baseJet₀ l))
    (p bits : ℕ) (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reserve Hbudget recvHeight aMax : ℝ)
    (hpSize : p^2 ≤ rows.card) (hpR : R^31 ≤ (p:ℝ))
    (budget :
      let g := fun l : FinitePlace F => Real.exp (U*f₀ l) * (l (J.factorial : F))⁻¹
      let s := fun l : InfinitePlace F => Real.exp (U*baseJet₀ l) * (max 1 V)^J
      let H₂ := U*H₀ + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
      (∀ l, Real.exp (rate l) * g l ≤ (2:ℝ)^b l) ∧
      (∀ l, (Fintype.card (JetIndex d (J+1)) : ℝ) * (Real.exp archBound * s l) ≤ (2:ℝ)^aa l) ∧
      let H := H₁ + H₂ + Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)
    0 ≤ H ∧ ballThreshold F + sample.card * H ≤ bits * Real.log 2 ∧
    0 ≤ reserve ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ reserve ∧
    (∀ w, 0 ≤ b w) ∧ (∀ w, 0 ≤ aa w) ∧
    (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
    (∀ v, aa v ≤ aMax) ∧
    (bits + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + reserve) * Real.log 2 ≤ costU ∧
    max ((2 : ℝ)^bits) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch),
    let a := fun u i => Q484.Mixed.jetConvolution (baseJet u i) (torusJet (y i) (χ u) (fun k => (weights u k : F)))
    let raw := fun u => productJet J (a u)
    let Y := JetIndex d J × (Fin d → ZMod N)
    ∃ U : Matrix Y Y F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) costU ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤ (2:ℝ)^recv) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤ (2:ℝ)^arch) ∧
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
    ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    (∀ (j : JetIndex d J) (k : Y) (left : Finset (Multiplicative (Fin d → ZMod N)))
      (addr₁ : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (right : (↥(primesOverFinset place (𝓞 F))) → Finset (Multiplicative (Fin d → ZMod N)))
      (addr₂ : (↥(primesOverFinset place (𝓞 F))) → Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (same : ∀ v, left.map addr₁.toEmbedding = (right v).map (addr₂ v).toEmbedding)
      (weight : (↥(primesOverFinset place (𝓞 F))) → Multiplicative (Fin d → ZMod N) → ℝ)
      (nonneg : ∀ v y, 0 ≤ weight v y),
      let cost := fun (τ : ↥(primesOverFinset place (𝓞 F))) (y : Multiplicative (Fin d → ZMod N)) =>
        ‖algebraMap F (receiveField F q place τ) ((raw u * U) (j,y.toAdd) k)‖
      let bound := fun _ : ↥(primesOverFinset place (𝓞 F)) => (2:ℝ)^recv
      let rows := left.map addr₁.toEmbedding
      let lost := rows ∩ except u
      let retained := rows \ except u
      let total := fun v => ∑ z : {z // z ∈ right v ∧ addr₂ v z ∉ except u},
        weight v (addr₂ v z.val) * cost v (addr₂ v z.val)
      let mass := fun v => ∑ z : {z // z ∈ right v ∧ addr₂ v z ∉ except u},
        weight v (addr₂ v z.val)
      lost.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      retained.card + lost.card = left.card ∧
      (∀ v z, z ∈ right v → addr₂ v z ∉ except u → cost v (addr₂ v z) ≤ bound v) ∧
      (∀ v, total v ≤ bound v * mass v) ∧
      (∀ places : Finset (↥(primesOverFinset place (𝓞 F))), (∑ v ∈ places, total v) ≤ ∑ v ∈ places, bound v * mass v) ∧
      ∀ v, retained.card + lost.card = (right v).card ∧
      ∀ y ∈ retained, addr₁.symm y ∈ left ∧ (addr₂ v).symm y ∈ right v ∧
      let w := y.toAdd ∘ idx.symm
      (ok y.toAdd ∧ keep y) ∧ nonzero y.toAdd ∧
      let marked : (F →ₐ[ℚ] ℂ) → (killedBy N B ≃+ ZMod N × ZMod N) → Prop := fun ρ β' =>
        let σ := ρ.toRingHom.comp (algebraMap L F)
        letI := σ.toAlgebra
        let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
        ∃ hτ : U.det ≠ 0,
        let Ω := canonicalFrame U hτ
        (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
        U.det = twistTau ∧
        let w' := chosenBasisChange β β' (r ρ) w
        (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
        (∀ i, chosenGeneratorBase β' w' i ≠ 0 ↔ chosenGeneratorBase β w i ≠ 0) ∧
        (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
        ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
        twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
          samplePeriodMatrix I (PairIndex I) U *
            (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x)
      ∀ (ρ₁ ρ₂ : F →ₐ[ℚ] ℂ) (β₁ β₂ : killedBy N B ≃+ ZMod N × ZMod N),
        marked ρ₁ β₁ ∧ marked ρ₂ β₂ ∧
        ∀ i, chosenGeneratorBase β₁ (chosenBasisChange β β₁ (r ρ₁) w) i ≠ 0 ↔
          chosenGeneratorBase β₂ (chosenBasisChange β β₂ (r ρ₂) w) i ≠ 0) ∧
    ∀ (j : JetIndex d J) (k : Y) (left : Finset (Multiplicative (Fin d → ZMod N)))
      (addr₁ : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (right : (F →+* ℂ) → Finset (Multiplicative (Fin d → ZMod N)))
      (addr₂ : (F →+* ℂ) → Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (same : ∀ v, left.map addr₁.toEmbedding = (right v).map (addr₂ v).toEmbedding)
      (weight : (F →+* ℂ) → Multiplicative (Fin d → ZMod N) → ℝ)
      (nonneg : ∀ v y, 0 ≤ weight v y),
      let cost := fun (τ : F →+* ℂ) (y : Multiplicative (Fin d → ZMod N)) =>
        ‖τ ((raw u * U) (j,y.toAdd) k)‖
      let bound := fun _ : F →+* ℂ => (2:ℝ)^arch
      let rows := left.map addr₁.toEmbedding
      let lost := rows ∩ except u
      let retained := rows \ except u
      let total := fun v => ∑ z : {z // z ∈ right v ∧ addr₂ v z ∉ except u},
        weight v (addr₂ v z.val) * cost v (addr₂ v z.val)
      let mass := fun v => ∑ z : {z // z ∈ right v ∧ addr₂ v z ∉ except u},
        weight v (addr₂ v z.val)
      lost.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      retained.card + lost.card = left.card ∧
      (∀ v z, z ∈ right v → addr₂ v z ∉ except u → cost v (addr₂ v z) ≤ bound v) ∧
      (∀ v, total v ≤ bound v * mass v) ∧
      (∀ places : Finset (F →+* ℂ), (∑ v ∈ places, total v) ≤ ∑ v ∈ places, bound v * mass v) ∧
      ∀ v, retained.card + lost.card = (right v).card ∧
      ∀ y ∈ retained, addr₁.symm y ∈ left ∧ (addr₂ v).symm y ∈ right v ∧
      let w := y.toAdd ∘ idx.symm
      (ok y.toAdd ∧ keep y) ∧ nonzero y.toAdd ∧
      let marked : (F →ₐ[ℚ] ℂ) → (killedBy N B ≃+ ZMod N × ZMod N) → Prop := fun ρ β' =>
        let σ := ρ.toRingHom.comp (algebraMap L F)
        letI := σ.toAlgebra
        let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
        ∃ hτ : U.det ≠ 0,
        let Ω := canonicalFrame U hτ
        (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
        U.det = twistTau ∧
        let w' := chosenBasisChange β β' (r ρ) w
        (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
        (∀ i, chosenGeneratorBase β' w' i ≠ 0 ↔ chosenGeneratorBase β w i ≠ 0) ∧
        (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
        ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
        twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
          samplePeriodMatrix I (PairIndex I) U *
            (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x)
      ∀ (ρ₁ ρ₂ : F →ₐ[ℚ] ℂ) (β₁ β₂ : killedBy N B ≃+ ZMod N × ZMod N),
        marked ρ₁ β₁ ∧ marked ρ₂ β₂ ∧
        ∀ i, chosenGeneratorBase β₁ (chosenBasisChange β β₁ (r ρ₁) w) i ≠ 0 ↔
          chosenGeneratorBase β₂ (chosenBasisChange β β₂ (r ρ₂) w) i ≠ 0 := by
  intro F B I _ _ _ _ _ _ _ _ _ N _ root β row col d idx U₀ R ok keep except hnum hkeep nonzero hzeroRows norm
  intro _ Base _ _ _ q _ place _ _ fw hR J costU recv arch T _ _ n dim m enc ιe label ρ _ base
  intro C Q pureLabel hl freq polys okF okA rows count hs hf har address sample
  let _ := (sectionConstants C).toAlgebra
  intro h D P hp Z degP degZ heightP G B₀ boundA G₁ heightF hd he hc hw₁ hx hpA hwA hG hB ha hH hn hb hG₁
  intro a bad bad' H deg archBound reg torusBase baseJet finiteBad complexBad c H₁
  obtain ⟨_,_,ne,card,finiteCount,complexCount,rate,pos,archPos,regBound,hjoint,hfinite,hcomplex⟩ :=
    n7FullJoint27 enc ιe label C Q pureLabel hl J freq polys okF okA rows count hs hf har
      D P hp degP degZ heightP G B₀ boundA G₁ heightF hd he hc hw₁ hx hpA hwA hG hB ha hH hn hb hG₁
  refine ⟨rate,pos,archPos,regBound,?_⟩
  intro x degreeRow y χ weights hN hrow hy U V H₀ hU hχ hw f₀ a₀ hf₀ ha₀ hcost hfin harch
  intro p bits b aa reserve Hbudget recvHeight aMax hpSize hpR budget
  obtain ⟨finiteDyadic,complexDyadic,tail⟩ := budget
  exact n7CorrectedSource23 data root β row col idx (R:=R) ok keep except hnum hkeep nonzero
    hzeroRows norm q place fw hR (J:=J) (c:=c) (costU:=costU) (recv:=recv) (arch:=arch)
    baseJet x degreeRow y χ weights hN hrow hy hU hχ hw f₀ a₀ hf₀ ha₀ hcost hfin harch
    sample p bits finiteBad complexBad H₁ b aa reserve Hbudget recvHeight aMax
    (fun v => Real.exp (rate v)) (fun _ => Real.exp archBound) hjoint hfinite hcomplex
    ⟨finiteDyadic,complexDyadic,ne,hpSize.trans card.ge,hpR,finiteCount,complexCount,tail⟩
#print axioms n7SampleInput28
end Q484.HeightFull
