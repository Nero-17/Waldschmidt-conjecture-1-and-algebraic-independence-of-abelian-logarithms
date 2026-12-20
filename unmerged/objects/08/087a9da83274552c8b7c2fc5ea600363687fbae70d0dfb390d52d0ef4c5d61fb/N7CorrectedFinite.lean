import Q484.HeightFull.N7PlaceRowsActual
import Q484.MixedFull.JetRowCosts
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
theorem n7CorrectedFinite {c₀ g₂ : L}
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
      (a : U₀ → (Fin d → ZMod N) → (Fin d → ℕ) → F)
      (jets : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU recv arch),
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
  intro _ Base _ _ _ q _ place _ _ fw hR J c costU recv arch a jets raw Y
  obtain ⟨U,rank,env,fin,cplx⟩ := physicalJetCosts q place fw hR a jets
  obtain ⟨r,hr⟩ := n7PlaceRowsActual data root β row col idx (R:=R) ok keep except hnum hkeep nonzero hzeroRows norm
  refine ⟨U,rank,env,fin,cplx,r,fun u => ⟨(hr u).1,?_,?_⟩⟩
  · intro j k left addr₁ right addr₂ same weight nonneg cost bound
    exact (hr u).2 (↥(primesOverFinset place (𝓞 F))) left addr₁ right addr₂ same weight cost bound nonneg
      (fun τ x _ _ => fin τ u (j,(addr₁ x).toAdd) k)
  · intro j k left addr₁ right addr₂ same weight nonneg cost bound
    exact (hr u).2 (F →+* ℂ) left addr₁ right addr₂ same weight cost bound nonneg
      (fun τ x _ _ => cplx τ u (j,(addr₁ x).toAdd) k)
#print axioms n7CorrectedFinite
end Q484.HeightFull
