import Q484.HeightFull.Rank61AllComplexData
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
theorem n6DoubleHallRows
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (hd : E.degree = 1) (c : Fin E.degree → L) (k : Fin E.degree)
    (hn : c k ≠ 0) (readout : VectorArchReadout e E s c k)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
      ∀ {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
      (badRows : Finset (Multiplicative (Fin d → ZMod N)))
      (ok : (Fin d → ZMod N) → Prop)
      (_ : ∀ y ∉ badRows, ok y.toAdd),
    ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
        HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∃ data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s (c k) g₂,
    (∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap L F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N)
      (y : Multiplicative (Fin d → ZMod N)), y ∉ badRows →
      let w := y.toAdd ∘ idx.symm
      ok y.toAdd ∧
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
        samplePeriodMatrix I (PairIndex I) U *
          (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x) := by
  obtain ⟨data, norm, hall⟩ := rank61AllComplexData he hd c k hn readout g₂ g₃ image family
  refine ⟨data,norm,?_⟩
  intro F B I _ _ _ _ _ _ _ _ _ N _ root β row col d idx badRows ok hgoodRows
  obtain ⟨r,hr⟩ := hall root β row col
  refine ⟨r,?_⟩
  intro ρ σ
  letI := σ.toAlgebra
  obtain ⟨hτ,hv,dt,hcols⟩ := hr ρ
  refine ⟨hτ,hv,dt,?_⟩
  intro β' y hy w
  exact ⟨hgoodRows y hy,hcols β' w⟩
#print axioms n6DoubleHallRows
end Q484.HeightFull
