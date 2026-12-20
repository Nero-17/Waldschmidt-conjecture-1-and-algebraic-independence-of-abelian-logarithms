import Q484.HeightFull.Rank61AllComplexData
import Q484.HeightFull.Rank61SingleTransport
import Q484.HeightFull.Rank61UseSingle
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} 
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
theorem n6Family
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (hd : E.degree = 1) (c : Fin E.degree → L) (k : Fin E.degree)
    (hn : c k ≠ 0) (readout : VectorArchReadout e E s c k)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
      ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
        HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∃ data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s (c k) g₂,
    (∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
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
    (∀ {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I))
      (π : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Multiplicative (Fin d → ZMod N)),
      let w := ((π t).toAdd ∘ e₁.symm) ∘ collapseCol
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      ((∀ i, chosenGeneratorBase β' w' i ≠ 0) ↔ (∀ i, chosenGeneratorBase β w i ≠ 0)) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
      IsUnit M ∧ twistTau • M =
        singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
          (singleTransport row col F).map (eval₂Hom ρ.toRingHom x) := by
  obtain ⟨data,hζ,hall⟩ := rank61AllComplexData (E:=E) (e:=e) (s:=s) he hd c k hn readout g₂ g₃ image family
  refine ⟨data,hζ,?_⟩
  intro F B I _ _ _ _ _ _ _ _ _ _ N _ root β row col
  obtain ⟨r,hr⟩ := hall root β row col
  refine ⟨r,?_⟩
  intro ρ σ
  letI := σ.toAlgebra
  let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
  obtain ⟨hτ,hv,dt,hw⟩ := hr ρ
  refine ⟨hτ,hv,dt,?_,?_⟩
  · intro d e₁ π β' t
    obtain ⟨base,tor,_⟩ := hw β' (((π t).toAdd ∘ e₁.symm) ∘ collapseCol)
    refine ⟨base,?_,tor⟩
    exact forall_congr' fun i => not_congr (Iff.of_eq (congrArg (fun y => y = 0) (base i)))
  intro x n hn M
  have hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v =
      periodPair (U.det • (canonicalFrame U hτ).symm v) := (exists_frame U hτ).choose_spec
  refine ⟨(singleMatrix_increment row col x n hn (canonicalFrame U hτ) U hτ hU).1,?_⟩
  have he : U.det = twistTau := dt
  rw [← he]
  exact rank61SingleTransport row col ρ.toRingHom x n hn (canonicalFrame U hτ) U hτ hU
#print axioms n6Family
end Q484.HeightFull
