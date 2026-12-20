import Q484.HeightFull.N7CorrectedFinite
import Q484.MixedFull.TrueGridCosts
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
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
open Q484.Mixed Q484.Smooth NumberField IsDedekindDomain Q484.Readout Q484.Criterion
open scoped NumberField
set_option maxRecDepth 8192
theorem n7CorrectedSource23 {c₀ g₂ : L}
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
      (fw : complexBallApproximation F) (hR : 0 ≤ R) {J c : ℕ} {costU recv arch : ℝ}
      {T : Type} [Fintype T]
    (baseJet : U₀ → (Fin d → ZMod N) → (Fin d → ℕ) → F) (x : T → Fˣ) (degreeRow : (Fin d → ZMod N) → ℕ) (y : (Fin d → ZMod N) → T → Fˣ)
    (χ : U₀ → T → ℤ) (weights : U₀ → Fin d → ℤ)
    (hN : 0 < N) (hrow : ∀ i, degreeRow i ≤ N) (hy : ∀ i t, (y i t : F)^N = (x t : F)^degreeRow i)
    {U V H₀ : ℝ} (hU : 0 ≤ U) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ U)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ V)
    (f₀ : FinitePlace F → ℝ) (baseJet₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ l, 0 ≤ f₀ l) (ha₀ : ∀ l, 0 ≤ baseJet₀ l) (hcost : ∀ v, coefficientCost v f₀ baseJet₀ ≤ H₀)
    (hfin : ∀ (l : FinitePlace F) t, l (x t : F) ≤ Real.exp (f₀ l) ∧ l ((x t : F)⁻¹) ≤ Real.exp (f₀ l))
    (harch : ∀ (l : InfinitePlace F) t, ‖l.embedding (x t : F)‖ ≤ Real.exp (baseJet₀ l) ∧
      ‖l.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (baseJet₀ l))

    (sample : Finset (Fin d → ZMod N)) (p bits : ℕ) (bad : FinitePlace F → Finset (Fin d → ZMod N))
    (bad' : InfinitePlace F → Finset (Fin d → ZMod N)) (H₁ : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (reserve Hbudget recvHeight aMax : ℝ)
    (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ)
    (ha : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ baseJet u y j = z) H₁)
    (hf : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → l (baseJet u i k) ≤ f l)
    (hr : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ‖l.embedding (baseJet u i k)‖ ≤ r l)
    (budget :
      let g := fun l : FinitePlace F => Real.exp (U*f₀ l) * (l (J.factorial : F))⁻¹
      let s := fun l : InfinitePlace F => Real.exp (U*baseJet₀ l) * (max 1 V)^J
      let H₂ := U*H₀ + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
      (∀ l, f l * g l ≤ (2:ℝ)^b l) ∧
      (∀ l, (Fintype.card (JetIndex d (J+1)) : ℝ) * (r l * s l) ≤ (2:ℝ)^aa l) ∧
      let H := H₁ + H₂ + Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)
    sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
    (∀ l (x : Fin d → ZMod N), (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
    (∀ l (x : Fin d → ZMod N), (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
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
  intro _ Base _ _ _ q _ place _ _ fw hR J c costU recv arch T _
  intro baseJet x degreeRow y χ weights hN hrow hy U V H₀ hU hχ hw f₀ a₀ hf₀ ha₀ hcost hfin harch
  intro sample p bits bad bad' H₁ b aa reserve Hbudget recvHeight aMax f r ha hf hr budget
  have jets := trueGridCosts q place J baseJet x degreeRow y χ weights hN hrow hy hU hχ hw
    f₀ a₀ hf₀ ha₀ hcost hfin harch R c costU recv arch sample p bits bad bad' H₁ b aa
    reserve Hbudget recvHeight aMax f r ha hf hr budget
  exact n7CorrectedFinite data root β row col idx (R:=R) ok keep except hnum hkeep nonzero
    hzeroRows norm q place fw hR (fun u i => Q484.Mixed.jetConvolution (baseJet u i)
      (torusJet (y i) (χ u) (fun k => (weights u k : F)))) jets
#print axioms n7CorrectedSource23
end Q484.HeightFull
