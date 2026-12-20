import Q484.HeightFull.N7ReceiveIntersection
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
theorem n7DoubleJointGood {c₀ g₂ : L}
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
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
    ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    ∀ (y : Multiplicative (Fin d → ZMod N)), y ∉ except u →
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
  obtain ⟨r,hr⟩ := n7ReceiveIntersection data root β row col idx (R:=R) ok keep except hnum hkeep norm
  refine ⟨r,fun u => ⟨hnum u,?_⟩⟩
  intro y hy w
  refine ⟨hkeep u y hy,hzeroRows _ (hkeep u y hy).1,?_⟩
  intro marked ρ₁ ρ₂ β₁ β₂
  have each (ρ : F →ₐ[ℚ] ℂ) (β' : killedBy N B ≃+ ZMod N × ZMod N) : marked ρ β' := by
    letI := (ρ.toRingHom.comp (algebraMap L F)).toAlgebra
    obtain ⟨hτ,hv,dt,hcols⟩ := hr ρ
    obtain ⟨_,hb,he,hi⟩ := (hcols u).2 β' y hy
    exact ⟨hτ,hv,dt,hb,fun i => Iff.of_eq (congrArg (fun z => z ≠ 0) (hb i)),he,hi⟩
  refine ⟨each ρ₁ β₁, each ρ₂ β₂,?_⟩
  intro i
  rw [chosenBasisChange_base β β₁ (r ρ₁) w i,chosenBasisChange_base β β₂ (r ρ₂) w i]
#print axioms n7DoubleJointGood
end Q484.HeightFull

